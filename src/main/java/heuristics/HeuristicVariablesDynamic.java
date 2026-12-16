/*
 * This file is part of the constraint solver ACE. 
 *
 * Copyright (c) 2026. All rights reserved.
 * Christophe Lecoutre, CRIL, Univ. Artois and CNRS. 
 * 
 * Licensed under the MIT License.
 * See LICENSE file in the project root for full license information.
 */

package heuristics;

import static heuristics.HeuristicVariablesDynamic.WdegVariant.ConstraintWeighting.CACD;
import static heuristics.HeuristicVariablesDynamic.WdegVariant.ConstraintWeighting.CACD_EXP;
import static heuristics.HeuristicVariablesDynamic.WdegVariant.ConstraintWeighting.CHS;
import static heuristics.HeuristicVariablesDynamic.WdegVariant.ConstraintWeighting.VAR;
import static utility.Kit.control;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import constraints.Constraint;
import heuristics.HeuristicVariablesDynamic.WdegVariant.ConstraintWeighting;
import interfaces.Observers.ObserverOnAssignments;
import interfaces.Observers.ObserverOnConflicts;
import interfaces.Observers.ObserverOnDecisions;
import interfaces.Observers.ObserverOnRuns;
import interfaces.Tags.TagMaximize;
import sets.SetDense;
import sets.SetSparse.SetSparseCnt;
import solver.Solver;
import solver.Solver.Branching;
import utility.Kit.ScoredVariable;
import variables.Domain;
import variables.DomainInfinite;
import variables.Variable;

/**
 * This is the root class for building dynamic variable ordering heuristics. It means that at each step of the search, such heuristic is solicited in order to
 * determine which variable has to be selected according to the current state of the problem.
 * 
 * @author Christophe Lecoutre
 */
public abstract class HeuristicVariablesDynamic extends HeuristicVariables {

	/**
	 * Three strategies to deal with fixed variables (i.e., variables with singleton domains) while not being explicitly assigned by the solver
	 */
	public enum SingletonStrategy {
		ANY, FIRST, LAST;
	}

	/*************************************************************************
	 * Intern auxiliary classes
	 *************************************************************************/

	public final class Freezer {

		public Variable[] frozen;

		private ScoredVariable[] scoredVariables;

		private int numRun = -2;

		public Freezer(int n) {
			control(solver.problem.priorityVars.length == 0);
			this.frozen = new Variable[n];
			this.scoredVariables = IntStream.range(0, n).mapToObj(i -> new ScoredVariable()).toArray(ScoredVariable[]::new);
			solver.restarter.freezer = this;
		}

		public boolean isCurrentlyFrozen() {
			return numRun == solver.restarter.numRun;
		}

		public void freezeAt(int numRun) {
			if (this.numRun == numRun)
				return;
			this.numRun = numRun;
			int nPast = solver.futVars.nPast();
			for (int i = 0; i < solver.futVars.nPast(); i++)
				frozen[i] = solver.futVars.getPast(i);
			int nFutures = 0;
			for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x))
				scoredVariables[nFutures++].set(x, scoreOptimizedOf(x));
			Arrays.sort(scoredVariables, 0, nFutures);
			for (int i = 0; i < nFutures; i++)
				frozen[nPast + i] = scoredVariables[i].x;
		}
	}

	public final class SingletonManager {

		public Variable[] store1, store2; // stores of non singleton variables

		public int limit = -1; // limit in store1 (-1 if uninitialized)

		private int lastDepthOfBuilding;

		private int margin;

		public SingletonManager(int n) {
			this.store1 = new Variable[n];
			this.store2 = new Variable[n];
			this.limit = -1;
			this.margin = solver.head.control.varh.discardSingletonsMargin;
		}

		public void possiblyClearCurrentList() {
			if (solver.depth() < lastDepthOfBuilding)
				limit = -1;
		}

		public void possiblyUpdateList(int newLimit) {
			assert limit == -1 || limit > newLimit : " limit " + limit + " vs " + newLimit;
			if (limit == -1 || limit - newLimit > margin) {
				Variable[] tmp = store1;
				store1 = store2;
				store2 = tmp;
				limit = newLimit;
				lastDepthOfBuilding = solver.depth();
			}
		}
	}

	public final class SafeSelector {

		private static final int MAX = 50;

		public Variable[] variables;

		public double[] scores;

		public int size;

		public int capacity;

		public int safeSize;

		public int currentSafeIndex;

		public double best2;

		public SafeSelector() {
			this.variables = new Variable[MAX];
			this.scores = new double[MAX];
			this.reset(solver.head.control.varh.safeSelectionCapacity);
		}

		public void reset(int capacity) {
			control(capacity <= MAX);
			this.capacity = capacity;
			this.size = 0;
			this.safeSize = 0;
			this.currentSafeIndex = 0;
			this.best2 = -1;
		}

		public void reset() {
			reset(solver.head.control.varh.safeSelectionCapacity);
		}

		public void addPossibly(Variable x, double score) {
			double score2 = scoreIfBinaryDomainOf(x); // we only deal with heuristics that maximizes (no need to care about the multiplier)
			if (x.dom.size() > 2)
				best2 = Math.max(best2, score2);
			else {
				assert x.dom.size() == 2 && size <= capacity && score2 == scoreOf(x); // idem; no need to care about the multiplier
				if (score2 <= best2)
					return;
				if (size == capacity) {
					if (scores[size - 1] >= score) // not better
						return;
					for (int i = size - 2; i >= 0; i--) {
						if (scores[i] >= score) {
							variables[i + 1] = x;
							scores[i + 1] = score;
							break;
						} else {
							variables[i + 1] = variables[i];
							scores[i + 1] = scores[i];
							if (i == 0) {
								variables[0] = x;
								scores[0] = score;
							}
						}
					}
				} else { // we insert it because there is room
					int pos = size;
					for (int i = size - 1; i >= 0; i--)
						if (score > scores[i])
							pos--;
					for (int i = size - 1; i >= pos; i--) {
						variables[i + 1] = variables[i];
						scores[i + 1] = scores[i];
					}
					variables[pos] = x;
					scores[pos] = score;
					size++;
				}
			}
		}

		public int buildSafeSelection() { // with respect to the best score if non-binary domains are assumed to be binary
			assert IntStream.range(0, size - 1).allMatch(i -> scores[i] >= scores[i + 1]);

			safeSize = size;
			for (int i = 0; i < size; i++)
				if (scores[i] <= best2) {
					safeSize = i;
					break;
				}
			// if (safeSize > 0)
			// System.out.println("best2 " + best2 + " bests " + Kit.join(IntStream.range(0, size).mapToObj(i -> variables[i] + " " + scores[i])) + " safeSize "
			// + safeSize);
			return safeSize;
		}

		public Variable getSafeVariable() {
			for (int i = currentSafeIndex; i < safeSize; i++) {
				Variable x = variables[currentSafeIndex++];
				if (x.dom.size() > 1)
					return x;
			}
			return null;
		}

	}

	/*************************************************************************
	 * Fields and methods
	 *************************************************************************/

	private int lastDepthWithOnlySingletons = Integer.MAX_VALUE;

	public final Freezer freezer;

	public final SingletonManager singletonManager;

	public final SafeSelector safeSelector;

	private int nCalls;

	private double prevBestScore;
	private int prevCall = -2;

	public HeuristicVariablesDynamic(Solver solver, boolean anti) {
		super(solver, anti);
		int n = solver.problem.variables.length;
		this.freezer = solver.head.control.varh.frozen ? new Freezer(n) : null;
		// this.nonSingletonVariables = solver.head.control.varh.discardSingletons ? new SetDenseReversible(n, n) : null;
		this.singletonManager = solver.head.control.varh.discardSingletonsDuringSearchLimit <= solver.problem.variables.length ? new SingletonManager(n) : null;
		this.safeSelector = solver.head.control.varh.safeSelectionCapacity > 1
				&& (this instanceof WdegOnDom || this instanceof FrbaOnDom || this instanceof PickOnDom || this instanceof RunRobin) ? new SafeSelector()
						: null;
	}

	@Override
	protected Variable bestUnpriorityVariable() {
		assert solver.futVars.size() > 0;
		if (freezer != null && freezer.isCurrentlyFrozen())
			return freezer.frozen[solver.futVars.nPast()];

		nCalls++;
		if (solver.head.control.solving.branching != Branching.BIN) { // if not binary branching
			Variable x = solver.decisions.varOfLastDecisionIf(false);
			if (x != null)
				return x;
		}
		if (options.lc > 0) { // if last-conflict mode
			Variable x = solver.lastConflict.priorityVariable();
			if (x != null && (options.lc1 || x.dom.size() > 1))
				return x;
		}
		// if (nCalls % 2 == 0 && solver.head.control.varh.secondScored) {
		if (solver.head.control.varh.secondScored) {
			Variable x = bestScored.secondVariable(nCalls);
			if (x != null && x.dom.size() > 1)
				return x;
		}

		if (solver.head.control.varh.updateScores) {
			Variable x = bestScored.firstVariable();
			if (x != null && x.dom.size() > 1)
				return x;
		}

		// Variable bsv = bestScored.firstVariable();
		// if (bsv != null)
		// System.out.println("hhhhhh1 " + bsv + " " + " " + bestScored.store1 + " -- " + bestScored.store2);

		SafeSelector safeSelector = this.safeSelector != null && !(this instanceof RunRobin && ((RunRobin) this).currentIndex == 3) ? this.safeSelector : null;
		if (safeSelector != null) {
			Variable x = safeSelector.getSafeVariable();
			if (x != null) {
				return x;
			} else
				safeSelector.reset();
		}

		if (solver.head.control.varh.solutionPreserving > 0) {
			Variable x = solver.solutions.last.getVariable();
			if (x != null)
				return x;
		}

		bestScored.beforeIteration(nCalls, false);

		if (options.singleton == SingletonStrategy.LAST) {
			if (solver.depth() <= lastDepthWithOnlySingletons) {
				lastDepthWithOnlySingletons = Integer.MAX_VALUE;
				int nNonSingletons = 0;
				int limit = singletonManager == null ? -1 : singletonManager.limit;
				if (limit != -1) {
					for (int i = 0; i <= limit; i++) {
						Variable x = singletonManager.store1[i];
						if (x.dom.size() != 1) {
							bestScored.consider(x, scoreOptimizedOf(x));
							// if (options.quitWhenBetterThanPreviousChoice && prevCall + 1 == nCalls && bestScored.betterThan(prevBestScore)) {
							// prevBestScore = bestScored.score;
							// prevCall = nCalls;
							// return bestScored.variable;
							// }
							singletonManager.store2[nNonSingletons++] = x;
							if (safeSelector != null)
								safeSelector.addPossibly(x, scoreOptimizedOf(x));
						} else {
							if (solver.sticking != null && !x.assigned())
								solver.sticking[x.num] = x.dom.single();
						}
					}
				} else {
					for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x)) {
						if (options.connected && x.firstAssignedNeighbor() == null)
							continue;
						// if (solver.problem.dependencies != null && solver.problem.dependencies[x.num] != null &&
						// solver.problem.dependencies[x.num].dom.size() > 1) continue;
						// if (x.ctrs.length <= 1) continue;
						if (x.dom.size() != 1) {
							bestScored.consider(x, scoreOptimizedOf(x));
							// if (options.quitWhenBetterThanPreviousChoice && prevCall + 1 == nCalls && bestScored.betterThan(prevBestScore)) {
							// prevBestScore = bestScored.score;
							// prevCall = nCalls;
							// return bestScored.variable;
							// }
							if (singletonManager != null)
								singletonManager.store2[nNonSingletons++] = x;
							if (safeSelector != null)
								safeSelector.addPossibly(x, scoreOptimizedOf(x));
						} else {
							if (solver.sticking != null && !x.assigned())
								solver.sticking[x.num] = x.dom.single();
						}
					}
				}
				if (singletonManager != null)
					singletonManager.possiblyUpdateList(nNonSingletons - 1);
				if (bestScored.firstVariable() == null && !options.alwaysAssignAllVariables && !options.connected)
					return Variable.TAG;
			}
			if (bestScored.firstVariable() == null) {
				lastDepthWithOnlySingletons = solver.depth();
				return solver.futVars.first();
			}
		} else {
			boolean first = options.singleton == SingletonStrategy.FIRST;
			for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x)) {
				if (first && x.dom.size() == 1)
					return x;
				bestScored.consider(x, scoreOptimizedOf(x));
			}
			if (bestScored.firstVariable() == null) {
				return solver.futVars.first(); // possible if discardAux was set to true
			}
		}
		// if (options.quitWhenBetterThanPreviousChoice) {
		// prevBestScore = bestScored.score;
		// prevCall = nCalls;
		// }

		if (safeSelector != null) {
			safeSelector.buildSafeSelection();
		}
		// System.out.println("hhhhhh " + bsv + " " + bestScored.firstVariable() + " st1=" + bestScored.store1 + " -- st2=" + bestScored.store2);
		// if (bsv != null) {
		// if (bsv == bestScored.firstVariable())
		// cnt1++;
		// else {
		// cnt2++;
		// // if (scoreOptimizedOf(bsv) != scoreOptimizedOf(bestScored.firstVariable())) {
		// // System.out.println("pbbbb " + bsv + ": " + scoreOptimizedOf(bsv) + " vs " + bestScored.firstVariable() + " :" +
		// // scoreOptimizedOf(bestScored.firstVariable()));
		// // System.exit(1);
		// // }
		// }
		// if ((cnt1 + cnt2) % 1000 == 0)
		// System.out.println("cnnncncncncn " + cnt1 + " " + cnt2);
		// }

		return bestScored.firstVariable();
	}

	int cnt1 = 0, cnt2 = 0;

	// ************************************************************************
	// ***** Subclasses for classical and failure-based dynamic heuristics
	// ************************************************************************

	public static final class Ddeg extends HeuristicVariablesDynamic implements TagMaximize {

		public Ddeg(Solver solver, boolean anti) {
			super(solver, anti);
		}

		@Override
		public double scoreOf(Variable x) {
			return x.ddeg();
		}
	}

	public static final class DdegOnDom extends HeuristicVariablesDynamic implements TagMaximize {

		public DdegOnDom(Solver solver, boolean anti) {
			super(solver, anti);
		}

		@Override
		public double scoreOf(Variable x) {
			return x.ddegOnDom();
		}
	}

	public static final class Dom extends HeuristicVariablesDynamic {

		public Dom(Solver solver, boolean anti) {
			super(solver, anti);
		}

		@Override
		public double scoreOf(Variable x) {
			return x.dom.size();
		}
	}

	public static final class Regret extends HeuristicVariablesDynamic implements TagMaximize {

		public Regret(Solver solver, boolean anti) {
			super(solver, anti);
		}

		@Override
		public double scoreOf(Variable x) {
			return x.dom.regretValue();
		}
	}

	public static final class FrOnDom extends HeuristicVariablesDynamic implements TagMaximize {

		public FrOnDom(Solver solver, boolean anti) {
			super(solver, anti);
		}

		@Override
		public double scoreOf(Variable x) {
			return x.frOnDom();
		}
	}

	public static final class FrbaOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, TagMaximize {

		// private final VarAssignments[] varAssignments;

		public FrbaOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			// this.varAssignments = solver.stats.varAssignments;
		}

		@Override
		public void reset() {
			solver.stats.clearVarAssignments();
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("stats");
				reset();
			}
		}

		@Override
		public double scoreOf(Variable x) {
			// return x.specificWeight * x.frbaOnDom();
			return x.specificWeight * solver.stats.varAssignments[x.num].failureAgedRate() / x.dom.size();
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			return x.specificWeight * solver.stats.varAssignments[x.num].failureAgedRate() / 2;
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			solver.stats.varAssignments[x.num].whenImpactlessAssignment(a);
		}
	}

	public static final class FrbaOnDom2 extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnDecisions, ObserverOnConflicts, TagMaximize {

		private int nFailed;

		private int[] nPos, nNeg;

		private int[] nPosFailed, nNegFailed;

		private int[] lastFailed;

		public FrbaOnDom2(Solver solver, boolean anti) {
			super(solver, anti);
			int n = solver.problem.variables.length;
			this.nPos = new int[n];
			this.nNeg = new int[n];
			this.nPosFailed = new int[n];
			this.nNegFailed = new int[n];
			this.lastFailed = new int[n];
		}

		@Override
		public void reset() {
			Arrays.fill(nPos, 2); // so as to have 0.5 as failure rate initially
			Arrays.fill(nPosFailed, 1); // so as to have 0.5 as failure rate initially
			Arrays.fill(nNeg, 0);
			Arrays.fill(nNegFailed, 0);
			Arrays.fill(lastFailed, 0);
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("stats");
				reset();
			}
		}

		public void beforePositiveDecision(Variable x, int a) {
			nPos[x.num]++;
		}

		public void beforeNegativeDecision(Variable x, int a) {
			nNeg[x.num]++;
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			nFailed++;
			if (solver.decisions.set.size() > 0) {
				Variable y = solver.decisions.varOfLastDecision();
				boolean pos = solver.decisions.isLastPositive();
				if (pos)
					nPosFailed[y.num]++;
				else
					nNegFailed[y.num]++;
				lastFailed[y.num] = nFailed;
			}
		}

		@Override
		public void whenBacktrack() {
		}

		@Override
		public double scoreOf(Variable x) {
			double frba = (nPosFailed[x.num] + nNegFailed[x.num]) / ((double) nPos[x.num] + nNeg[x.num]) + (1 / (double) (nFailed - lastFailed[x.num] + 1));
			return x.specificWeight * frba / x.dom.size();
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			double frba = (nPosFailed[x.num] + nNegFailed[x.num]) / ((double) nPos[x.num] + nNeg[x.num]) + (1 / (double) (nFailed - lastFailed[x.num] + 1));
			return x.specificWeight * frba / 2;
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			solver.stats.varAssignments[x.num].whenImpactlessAssignment(a);
		}
	}

	public static final class FrbaOnDom3 extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnDecisions, ObserverOnConflicts, TagMaximize {

		private int nFailed;

		private int[] nDecisions;

		private int[] scoreFailed;

		private int[] lastFailedTime;

		public FrbaOnDom3(Solver solver, boolean anti) {
			super(solver, anti);
			int n = solver.problem.variables.length;
			this.nDecisions = new int[n];
			this.scoreFailed = new int[n];
			this.lastFailedTime = new int[n];
		}

		@Override
		public void reset() {
			nFailed = 0;
			Arrays.fill(nDecisions, 2); // so as to have 0.5 as failure rate initially
			Arrays.fill(scoreFailed, 1); // so as to have 0.5 as failure rate initially
			Arrays.fill(lastFailedTime, 0);
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("stats");
				reset();
			}
		}

		public void beforePositiveDecision(Variable x, int a) {
			nDecisions[x.num]++;
		}

		public void beforeNegativeDecision(Variable x, int a) {
			nDecisions[x.num]++;
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			nFailed++;
			if (solver.decisions.set.size() > 0) {
				Variable y = solver.decisions.varOfLastDecision();
				scoreFailed[y.num] += Math.min(6, y.dom.size());
				// if (pos) // scoreFailed[y.num]++;
				// else // scoreFailed[y.num] += 2;
				lastFailedTime[y.num] = nFailed;
			}
		}

		@Override
		public void whenBacktrack() {
		}

		@Override
		public double scoreOf(Variable x) {
			double frba = (scoreFailed[x.num]) / ((double) nDecisions[x.num]) + (1 / (double) (nFailed - lastFailedTime[x.num] + 1));
			return x.specificWeight * frba / x.dom.size();
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			double frba = (scoreFailed[x.num]) / ((double) nDecisions[x.num]) + (1 / (double) (nFailed - lastFailedTime[x.num] + 1));
			return x.specificWeight * frba / 2;
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			solver.stats.varAssignments[x.num].whenImpactlessAssignment(a);
		}
	}

	public static final class PickOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnConflicts, TagMaximize {

		private final long[] nPicks;

		private int pickMode;

		public PickOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.nPicks = new long[solver.problem.variables.length];
			this.pickMode = solver.head.control.varh.pickMode;
			reset();
		}

		@Override
		public void reset() {
			Arrays.fill(nPicks, 0);
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("picks");
				reset();
			}
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			if (freezer != null && freezer.isCurrentlyFrozen())
				return;
			int p = pickMode < 2 ? 0 : pickMode == 2 ? 100 : ((nPicks.length - solver.depth()) * 100) / nPicks.length;
			SetSparseCnt impactful = solver.propagation.queue.impactfulVariables;
			int total = (int) impactful.total;
			for (int i = impactful.limit; i >= 0; i--) {
				int num = impactful.dense[i];
				long cnt = impactful.cnts[num];
				nPicks[num] += pickMode < 2 ? cnt : 1 + (p * cnt / total);
			}
		}

		@Override
		public void whenBacktrack() {
		}

		@Override
		public double scoreOf(Variable x) {
			return (x.specificWeight * nPicks[x.num]) / (double) x.dom.size();
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			return (x.specificWeight * nPicks[x.num]) / 2.0;
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			nPicks[x.num]--;
		}
	}

	public static final class SingOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, TagMaximize {

		private final int[] nSings;

		public SingOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.nSings = new int[solver.problem.variables.length];
		}

		@Override
		public void reset() {
			Arrays.fill(nSings, 0);
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("sings");
				reset();
			}
		}

		@Override
		public double scoreOf(Variable x) {
			if (x.dom.size() == 1 && x.dom.lastRemovedLevel() == solver.depth())
				nSings[x.num] += solver.problem.variables.length - solver.depth();
			return nSings[x.num] / (double) x.dom.size();
		}
	}

	public static final class WipeOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnConflicts, TagMaximize {
		// equivalent to WdegOnDom with variant=VAR

		private final int[] nWipes;

		public WipeOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.nWipes = new int[solver.problem.variables.length];
		}

		@Override
		public void reset() {
			Arrays.fill(nWipes, 0);
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("wipes");
				reset();
			}
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			nWipes[x.num]++;
		}

		@Override
		public void whenBacktrack() {
		}

		@Override
		public double scoreOf(Variable x) {
			return nWipes[x.num] / (double) x.dom.size();
		}
	}

	// public static final class OrgnOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnConflicts, TagMaximize {
	//
	// private int mode;
	// private int size = 3;
	//
	// private final long[] cnts;
	// private final long[] lastFailed;
	//
	// private Set<Integer> set;
	//
	// public OrgnOnDom(Solver solver, boolean anti) {
	// super(solver, anti);
	// this.mode = solver.head.control.varh.pickMode;
	// this.cnts = new long[solver.problem.variables.length];
	// this.lastFailed = this.mode == 0 ? null : new long[solver.problem.variables.length];
	// this.set = new LinkedHashSet<Integer>();
	// }
	//
	// @Override
	// public void reset() {
	// Arrays.fill(cnts, 0);
	// }
	//
	// @Override
	// public void beforeRun() {
	// if (runReset()) {
	// resettingMessage("stats");
	// reset();
	// }
	// }
	//
	// @Override
	// public void whenWipeout(Constraint c, Variable x) {
	// if (solver.depth() == 0)
	// return;
	//
	// int num = solver.futVars.lastPast().num; // because some propagators do not effectively prune values before failing
	// cnts[num]++;
	// set.clear();
	// set.add(num);
	//
	// if (lastFailed != null)
	// lastFailed[num] = solver.stats.nFailedAssignments;
	//
	// Domain dx = x.dom;
	// for (int a = dx.lastRemoved(); a != -1; a = dx.prevRemoved(a)) {
	// int level = dx.removedLevelOf(a);
	// if (level == 0)
	// break;
	// num = solver.futVars.getPast(level - 1).num;
	// if (!set.contains(num)) {
	// cnts[num]++;
	// set.add(num);
	// if (set.size() >= size)
	// break;
	// }
	// // cnts[y.num]++;
	// }
	//
	// }
	//
	// @Override
	// public void whenBacktrack() {
	// }
	//
	// @Override
	// public double scoreOf(Variable x) {
	// double r = 1;
	// if (mode == 1)
	// r = (1 / (double) (solver.stats.nFailedAssignments - lastFailed[x.num] + 1));
	// else if (mode == 2)
	// r = Math.sqrt((1 / (double) (solver.stats.nFailedAssignments - lastFailed[x.num] + 1)));
	// else if (mode == 3) {
	// r = (1 / (double) (solver.stats.nFailedAssignments - lastFailed[x.num] + 1));
	// r = r * r;
	// }
	// return cnts[x.num] * r / (double) x.dom.size();
	//
	// // (nFailed / (double) n) + (1 / (double) (solver.stats.nFailedAssignments - lastFailed[x.num] + 1));
	// }
	// }

	public static final class RunRobin extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnConflicts, TagMaximize {

		public HeuristicVariables[] pool;

		public HeuristicVariables current;

		public int currentIndex;

		private final boolean[] observerOnConflicts; // to avoid the expensive instanceof

		public RunRobin(Solver solver, boolean anti) {
			super(solver, anti);
			control(anti == false);
			List<HeuristicVariables> list = new ArrayList<>();
			for (char c : solver.head.control.general.runRobin.toCharArray()) {
				if (c == 'p')
					list.add(new PickOnDom(solver, anti));
				else if (c == 'w')
					list.add(new WdegOnDom(solver, anti));
				else if (c == 'f')
					list.add(new FrbaOnDom(solver, anti));
				else if (c == 'c')
					list.add(new Wdeg(solver, anti)); // cacd
				else if (c == 'd')
					list.add(new Dom(solver, anti));
				else if (c == 'q')
					list.add(new FrbaOnDom2(solver, anti));
				else if (c == 'o')
					list.add(new WipeOnDom(solver, anti));
				else
					throw new AssertionError("Pb");
			}
			this.pool = list.stream().toArray(HeuristicVariables[]::new);
			control(Stream.of(pool).allMatch(h -> h instanceof TagMaximize)
					&& Stream.of(solver.problem.variables).allMatch(x -> !(x.dom instanceof DomainInfinite)));
			this.observerOnConflicts = new boolean[pool.length];
			for (int i = 0; i < pool.length; i++)
				if (pool[i] instanceof ObserverOnConflicts)
					observerOnConflicts[i] = true;
		}

		@Override
		public void reset() {
			for (HeuristicVariables h : pool)
				h.reset();
		}

		@Override
		public void beforeRun() {
			int run = solver.restarter.numRun;
			currentIndex = run % pool.length;
			current = pool[currentIndex];
			if (current instanceof Wdeg)
				options.weighting = ConstraintWeighting.CACD;
			else if (current instanceof WdegOnDom)
				options.weighting = ConstraintWeighting.UNIT;
			// System.out.println("using " + current.getClass().getSimpleName());
			if (runReset()) {
				resettingMessage("heuristics data");
				for (HeuristicVariables h : pool)
					h.reset();
			}
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			if (current != null && observerOnConflicts[currentIndex]) // current instanceof ObserverOnConflicts)
				((ObserverOnConflicts) current).whenWipeout(c, x);
		}

		@Override
		public void whenBacktrack() {
		}

		@Override
		public double scoreOf(Variable x) {
			return current.scoreOf(x);
		}

		@Override
		public final double scoreOptimizedOf(Variable x) {
			return current.scoreOf(x); // because no need for a multiplier (all heuristics in RunRobin are about maximizing)
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			return current.scoreIfBinaryDomainOf(x);
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			current.newImpactlessAssignment(x, a);
		}
	}

	public static final class ProcOnDom extends HeuristicVariablesDynamic implements ObserverOnRuns, ObserverOnConflicts, TagMaximize {

		private final SetSparseCnt collected;

		private final long[] weights;

		private int pickMode;

		private int nb = 3;

		public ProcOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.collected = new SetSparseCnt(solver.problem.constraints.length);
			this.weights = new long[solver.problem.variables.length];
			this.pickMode = solver.head.control.varh.pickMode;
		}

		@Override
		public void reset() {
			Arrays.fill(weights, 0);
		}

		public ProcOnDom clearCollected() {
			collected.clear();
			return this;
		}

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("weights");
				reset();
			}
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			int p = pickMode < 2 ? 0 : pickMode == 2 ? 100 : ((weights.length - solver.depth()) * 100) / weights.length;
			int total = (int) collected.total;
			// int m = 0;
			for (int i = collected.limit; i >= 0; i--) {
				// m++;
				// if (m > nb)
				// break;
				int num = collected.dense[i];
				long cnt = collected.cnts[num];
				Constraint ctr = solver.problem.constraints[num];
				SetDense futvars = ctr.futvars;
				for (int k = futvars.limit; k >= 0; k--) {
					Variable y = ctr.scp[futvars.dense[k]];
					weights[y.num] += pickMode < 2 ? cnt : 1 + (p * cnt / total);
				}
			}
		}

		@Override
		public void whenBacktrack() {
		}

		public void update(int cnum, int bef, boolean consistent) {
			int nRemoved = solver.problem.nValueRemovals - bef;
			if (nRemoved > 0)
				collected.add(cnum, pickMode == 0 ? 1 : consistent ? nRemoved : 100);
		}

		@Override
		public double scoreOf(Variable x) {
			return weights[x.num] / (double) x.dom.size();
		}
	}

	// ************************************************************************
	// ***** Subclasses for Wdeg variants
	// ************************************************************************

	/**
	 * The subclasses of this class allow us to define the heuristics wdeg and wdeg/dom. There exists four variants for each of these two heuristics: VAR, UNIT,
	 * CACD and CHS.
	 */
	public static abstract class WdegVariant extends HeuristicVariablesDynamic
			implements ObserverOnRuns, ObserverOnAssignments, ObserverOnConflicts, TagMaximize {

		/**
		 * The four variants for constraint weighting.
		 * <ul>
		 * <li>VAR is a basic variant</li>
		 * <li>UNIT is for classical weighting, as described in "Boosting Systematic Search by Weighting Constraints", ECAI 2004: 146-150, by F. Boussemart, F.
		 * Hemery, C. Lecoutre, and L. Sais.</li>
		 * <li>cacd its variant, as described in "Refining Constraint Weighting", ICTAI 2019: 71-77 by H. Wattez, C. Lecoutre, A. Paparrizou, and S. Tabary</li>
		 * <li>CHS, as described in "Conflict history based search for constraint satisfaction problem", SAC 2019: 1117-1122 by D. Habet, and C. Terrioux</li>
		 * </ul>
		 */
		public static enum ConstraintWeighting {
			VAR, UNIT, UNIT_EXP, CACD, CACD_EXP, CHS;

			public boolean is_exp() {
				return this == UNIT_EXP || this == CACD_EXP;
			}
		}

		/**
		 * Constants used by CHS
		 */
		private static final double SMOOTHING = 0.995, ALPHA0 = 0.1, ALPHA_LIMIT = 0.06, ALPHA_DECREMENT = 0.000001;

		/**
		 * indicates the number of times a wipe-out occurred
		 */
		private int time;

		/**
		 * ctime[c] indicates the last time a wipe-out occurred for constraint c (not used by VAR)
		 */
		private int[] ctime;

		/**
		 * vscores[x] is the score (weight) of variable x (not used by CHS)
		 */
		public double[] vscores;

		/**
		 * cscores[c] is the score (weight) of constraint c (not used by VAR)
		 */
		public double[] cscores;

		/**
		 * cvscores[c][x] is the score (weight) of variable x in constraint c (used by UNIT and CACD)
		 */
		private double[][] cvscores;

		/**
		 * field used by CHS
		 */
		private double alpha;

		private Constraint lastWipeoutCtr;

		private int nSuccessiveWipeoutCtr;

		@Override
		public void beforeRun() {
			if (runReset()) {
				resettingMessage("weights");
				reset();
			}
			alpha = ALPHA0;
			if (options.weighting == CHS) { // smoothing
				for (int i = 0; i < cscores.length; i++)
					cscores[i] *= (Math.pow(SMOOTHING, (double) time - ctime[i]));
			}
		}

		@Override
		public void afterAssignment(Variable x, int a) {
			if (options.weighting != VAR && options.weighting != CHS)
				for (Constraint c : x.ctrs)
					if (c.futvars.size() == 1) {
						int y = c.futvars.dense[0]; // the other variable whose score must be updated
						vscores[c.scp[y].num] -= cvscores[c.num][y];
					}
		}

		@Override
		public void afterFailedAssignment(Variable x, int a) {
		}

		@Override
		public void afterUnassignment(Variable x) {
			if (options.weighting != VAR && options.weighting != CHS)
				for (Constraint c : x.ctrs)
					if (c.futvars.size() == 2) {
						// since a variable has just been unassigned, it means that there was only one future variable
						int y = c.futvars.dense[0]; // the other variable whose score must be updated
						vscores[c.scp[y].num] += cvscores[c.num][y];
					}
		}

		@Override
		public void whenWipeout(Constraint c, Variable x) {
			if (freezer != null && freezer.isCurrentlyFrozen())
				return;
			time++;
			if (options.weighting == VAR)
				vscores[x.num]++;
			else if (c != null) {
				if (options.weighting == CHS) {
					double r = 1.0 / (time - ctime[c.num]);
					double increment = alpha * (r - cscores[c.num]);
					cscores[c.num] += increment;
					alpha = Double.max(ALPHA_LIMIT, alpha - ALPHA_DECREMENT);
				} else {
					if (lastWipeoutCtr != c) {
						lastWipeoutCtr = c;
						nSuccessiveWipeoutCtr = 0;
					} else
						nSuccessiveWipeoutCtr++;

					double increment = 1;
					cscores[c.num] += increment; // just +1 in that case (can be useful for other objects, but not directly for wdeg)
					SetDense futvars = c.futvars;
					for (int i = futvars.limit; i >= 0; i--) {
						Variable y = c.scp[futvars.dense[i]];
						if (options.wopt && c.isNotResponsibleOfCurrentConflict(y))
							// if (options.wopt && y.dom.lastRemovedLevel() <= 0)
							continue;

						if (options.weighting == CACD || options.weighting == CACD_EXP) { // in this case, the increment is not 1 as for UNIT
							Domain dom = y.dom;
							// boolean test = false; // EXPERIMENTAL ; this variant does not seem to be interesting
							// if (test) {
							// int depth = solver.depth();
							// int nRemoved = 0;
							// for (int a = dom.lastRemoved(); a != -1; a = dom.prevRemoved(a)) {
							// if (dom.removedLevelOf(a) != depth)
							// break;
							// nRemoved++;
							// }
							// increment = 1.0 / (futvars.size() * (dom.size() + nRemoved));
							// } else

							increment = 1.0 / (futvars.size() * (dom.size() == 0 ? 0.5 : dom.size()));
						}
						increment = options.weighting.is_exp() ? increment * Math.pow(2, nSuccessiveWipeoutCtr) : increment;
						vscores[y.num] += increment;
						// if (futvars.size() > 1) // using this instead of the previous line ? (to avoid adding the increment twice when backtracking)
						// vscores[y.num] += increment;
						cvscores[c.num][futvars.dense[i]] += increment;
					}
				}
				ctime[c.num] = time;
			}
		}

		@Override
		public void whenBacktrack() {
		}

		public WdegVariant(Solver solver, boolean anti) {
			super(solver, anti);
			this.ctime = options.weighting != VAR ? new int[solver.problem.constraints.length] : null;
			this.vscores = options.weighting != CHS ? new double[solver.problem.variables.length] : null;
			this.cscores = options.weighting != VAR ? new double[solver.problem.constraints.length] : null;
			this.cvscores = options.weighting != VAR && options.weighting != CHS
					? Stream.of(solver.problem.constraints).map(c -> new double[c.scp.length]).toArray(double[][]::new)
					: null;

			// boolean b = false; // EXPERIMENTAL (code to be finalized or discarded)
			// if (b && solver.problem.optimizer != null && solver.problem.optimizer.ctr instanceof Sum) {
			// Sum c = (Sum) solver.problem.optimizer.ctr;
			// int[] coeffs = c instanceof SumSimple ? null : ((SumWeighted) c).coeffs;
			// long[] gaps = IntStream.range(0, c.scp.length).mapToLong(i -> Math.abs((coeffs == null ? 1 : coeffs[i]) *
			// c.scp[i].dom.distance())).toArray();
			// long minGap = LongStream.of(gaps).min().getAsLong();
			// for (int i = 0; i < c.scp.length; i++) {
			// vscores[c.scp[i].num] += 1 + gaps[i] - minGap; // Math.log(1 + gaps[i] - minGap) / Math.log(2);
			// }
			// }
		}

		@Override
		public void reset() {
			time = 0;
			if (ctime != null)
				Arrays.fill(ctime, 0);
			if (vscores != null)
				Arrays.fill(vscores, 0);
			if (cscores != null)
				Arrays.fill(cscores, 0);
			if (cvscores != null)
				for (double[] t : cvscores)
					Arrays.fill(t, 0);
		}
	}

	/**
	 * The heuristic wdeg (with its four variants: VAR, UNIT, CACD, CHS)
	 */
	public static final class Wdeg extends WdegVariant {

		private final boolean chs;

		public Wdeg(Solver solver, boolean anti) {
			super(solver, anti);
			this.chs = options.weighting == CHS;
		}

		@Override
		public double scoreOf(Variable x) {
			if (chs) {
				double d = 0;
				for (Constraint c : x.ctrs)
					if (c.futvars.size() > 1)
						d += cscores[c.num];
				return d;
			}
			return x.specificWeight * vscores[x.num];
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			vscores[x.num]--;
		}
	}

	/**
	 * The heuristic wdeg/dom (with its four variants: VAR, UNIT, CACD, CHS)
	 */
	public static class WdegOnDom extends WdegVariant {

		private final boolean chs;

		public WdegOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.chs = options.weighting == CHS;
		}

		@Override
		public double scoreOf(Variable x) {
			if (chs) {
				double d = 0;
				for (Constraint c : x.ctrs)
					if (c.futvars.size() > 1)
						d += cscores[c.num];
				return d / x.dom.size();
			}
			return x.specificWeight * vscores[x.num] / x.dom.size();
		}

		@Override
		public double scoreIfBinaryDomainOf(Variable x) {
			assert chs == false;
			return x.specificWeight * vscores[x.num] / 2;
		}

		@Override
		public void newImpactlessAssignment(Variable x, int a) {
			vscores[x.num]--;
		}
	}

	/**
	 * An implementation of COS (Conflict Ordering Search) based on wdeg/dom as underlying heuristic.
	 */
	public static final class Memory extends WdegOnDom {

		@Override
		public void beforeRun() {
			super.beforeRun();
			nOrdered = 0;
		}

		/**
		 * order[i] is the number of the ith variable to be assigned; valid only for i ranging from 0 to nOrdered-1.
		 */
		private final int[] order;

		/**
		 * Indicates how many variables are currently ordered in the array order
		 */
		private int nOrdered;

		private int posLastConflict = -1;

		public Memory(Solver solver, boolean anti) {
			super(solver, anti);
			this.order = new int[solver.problem.variables.length];
			control(!options.discardAux);
		}

		@Override
		protected final Variable bestUnpriorityVariable() {
			int pos = -1;
			for (int i = 0; i < nOrdered; i++)
				if (!solver.problem.variables[order[i]].assigned()) {
					pos = i;
					break;
				}
			if (pos != -1) {
				if (posLastConflict > pos) {
					control(posLastConflict < nOrdered);
					int vid = order[pos];
					order[pos] = order[posLastConflict];
					order[posLastConflict] = vid;
				}
				posLastConflict = pos;
			} else {
				bestScored.beforeIteration(0, false);
				solver.futVars.execute(x -> bestScored.consider(x, scoreOptimizedOf(x)));
				pos = posLastConflict = nOrdered;
				order[nOrdered++] = bestScored.firstVariable().num;
			}
			return solver.problem.variables[order[pos]];
		}

	}

	// ************************************************************************
	// ***** Subclasses for Activity/Impact
	// ************************************************************************

	/**
	 * The root class for activity-based and impact-based search heuristics. IMPORTANT: the code is for a basic variant of such heuristics. Certainly, better
	 * implementations or variants are possible.
	 */
	public static abstract class ActivityImpactAbstract extends HeuristicVariables implements ObserverOnRuns {
		protected Variable lastVar; // if null, either just after pre-processing, or singleton variable
		protected int lastDepth = -1;
		protected int[] lastSizes;

		/**
		 * Parameter used in the heuristic
		 */
		protected double alpha;

		@Override
		public void beforeRun() {
			lastVar = null;
			lastDepth = -1;
			for (int i = 0; i < lastSizes.length; i++)
				lastSizes[i] = solver.problem.variables[i].dom.size();
		}

		public ActivityImpactAbstract(Solver solver, boolean anti) {
			super(solver, anti);
			this.lastSizes = Stream.of(solver.problem.variables).mapToInt(x -> x.dom.size()).toArray();
			control(solver.head.control.solving.branching == Branching.BIN);
			control(solver.head.control.restarts.varhResetPeriod != 0);
		}

		protected abstract void update();

		@Override
		protected Variable bestUnpriorityVariable() {
			assert lastVar != null || solver.depth() > lastDepth : lastVar + " " + solver.depth() + " " + lastDepth;
			if (lastVar != null)
				update();
			bestScored.beforeIteration(0, true);
			for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x)) {
				if (x.dom.size() > 1 || options.singleton != SingletonStrategy.LAST) {
					lastSizes[x.num] = x.dom.size();
					bestScored.consider(x, scoreOptimizedOf(x));
				}
			}
			Variable best = bestScored.firstVariable();
			if (best == null) {
				assert options.singleton == SingletonStrategy.LAST || solver.head.control.varh.discardAux;
				return solver.futVars.first();
			}
			lastVar = best.dom.size() == 1 ? null : best;
			lastDepth = solver.depth();
			return best;
		}
	}

	/**
	 * Activity-based search heuristic is described in "Activity-Based Search for Black-Box Constraint Programming Solvers", CPAIOR 2012: 228-243 by L. Michel,
	 * and P. Van Hentenryck. Here, this is a basic variant. Certainly, better implementations or variants are possible.
	 */
	public static final class Activity extends ActivityImpactAbstract {

		/**
		 * activities[x] gives the current activity of variable x
		 */
		private double[] activities;

		@Override
		public void beforeRun() {
			super.beforeRun();
			if (runReset()) {
				resettingMessage("activities");
				Arrays.fill(activities, 0);
			}
		}

		public Activity(Solver solver, boolean anti) {
			super(solver, anti);
			alpha = 0.99; // alpha as an aging decay
			this.activities = new double[solver.problem.variables.length];
		}

		@Override
		protected void update() {
			if (solver.depth() > lastDepth) { // the last positive decision succeeded
				for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x))
					activities[x.num] = x.dom.size() != lastSizes[x.num] ? activities[x.num] + 1 : activities[x.num] * alpha;
			} else
				activities[lastVar.num] += 2; // because the last positive decision failed, so a big activity
		}

		@Override
		public double scoreOf(Variable x) {
			return -activities[x.num] / x.dom.size(); // minus because we have to minimize
		}
	}

	public static final class CrbsOnDom extends ActivityImpactAbstract { // implements TagMaximize {

		/**
		 * correlation matrix
		 */
		private int[][] a;

		private double theta = 0.1;

		@Override
		public void beforeRun() {
			super.beforeRun();
			if (runReset()) {
				resettingMessage("correlations");
				Stream.of(a).forEach(t -> Arrays.fill(t, 0));
			}
			int mod = solver.restarter.numRun % 3;
			theta = mod == 0 ? 0.1 : mod == 1 ? 0.5 : 0.9;
		}

		public CrbsOnDom(Solver solver, boolean anti) {
			super(solver, anti);
			this.a = new int[solver.problem.variables.length][solver.problem.variables.length];
		}

		@Override
		protected void update() {
			int i = lastVar.num;
			if (solver.depth() > lastDepth) { // the last positive decision succeeded
				for (int j = 0; j < a.length; j++) {
					if (i == j)
						a[i][i]--;
					else if (solver.problem.variables[j].dom.size() != lastSizes[j]) {
						a[i][j]++;
						a[j][i]++;

					} else {
						a[i][j]--;
						a[j][i]--;
					}
				}
			} else { // the last positive decision failed
				for (int j = 0; j < a.length; j++) {
					if (i == j)
						a[i][i] += 2;
					else {
						a[i][j]++;
						a[j][i]++;
					}
				}
			}
		}

		@Override
		public double scoreOf(Variable x) {
			int[] t = a[x.num];
			int sp = 0, sf = 0;
			for (Variable y : solver.problem.variables)
				if (y.assigned())
					sp += t[y.num];
				else
					sf += t[y.num];
			// return sf / (double) x.dom.size();
			// return sp / (double) x.dom.size();
			// return (sp + sf) / (double) x.dom.size();
			return (sp + theta * sf) / (double) x.dom.size();
		}
	}

	/**
	 * Impact-based search heuristic is described in "Impact-Based Search Strategies for Constraint Programming", CP 2004: 557-571 by P. Refalo. Here, this is a
	 * basic variant. Certainly, better implementations or variants are possible.
	 */
	public static final class Impact extends ActivityImpactAbstract {

		/**
		 * impacts[x] gives the current impact of variable x
		 */
		private double[] impacts;

		@Override
		public void beforeRun() {
			super.beforeRun();
			if (runReset()) {
				resettingMessage("impacts");
				Arrays.fill(impacts, 0);
			}
		}

		public Impact(Solver solver, boolean anti) {
			super(solver, anti);
			alpha = 0.1;
			impacts = new double[solver.problem.variables.length];
		}

		@Override
		protected void update() {
			double impact = 1;
			if (solver.depth() > lastDepth) // the last positive decision succeeded
				for (Variable x = solver.futVars.first(); x != null; x = solver.futVars.next(x))
					impact *= x.dom.size() / (double) lastSizes[x.num];
			else
				impact = 0; // because the last positive decision failed, so a big impact (0 is the strongest one)
			impacts[lastVar.num] = (1 - alpha) * impacts[lastVar.num] + alpha * impact;
			assert 0 <= impact && impact <= 1 && 0 <= impacts[lastVar.num] && impacts[lastVar.num] <= 1;
		}

		@Override
		public double scoreOf(Variable x) {
			return impacts[x.num]; // note that 0 as value is the strongest impact value (we minimize)
		}

	}

}
