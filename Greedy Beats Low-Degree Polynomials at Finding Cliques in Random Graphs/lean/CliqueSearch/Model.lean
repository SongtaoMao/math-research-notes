import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! # Random graphs, polynomial scores, and Wein's rounding rule

The graph law is Mathlib's binomial random graph on `Fin n`. A polynomial
degree bound is a bound on the degree of a representative on the Boolean
cube. Repeated powers of an edge indicator have the same value as that
indicator. Randomization is a product with an arbitrary probability space.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace CliqueSearch

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}
abbrev Score (n : ℕ) := Graph n → Fin n → ℝ
abbrev RandomScore (n : ℕ) (Ω : Type*) := Graph n → Ω → Fin n → ℝ

def edgeValue {n : ℕ} (G : Graph n) (e : Edge n) : ℝ := by
  classical
  exact if e.1 ∈ G.edgeSet then 1 else 0

def HasDegree {n : ℕ} (D : ℕ) (f : Score n) : Prop :=
  ∀ i, ∃ P : MvPolynomial (Edge n) ℝ, P.totalDegree ≤ D ∧
    ∀ G, MvPolynomial.eval (edgeValue G) P = f G i

def HasSeedDegree {n : ℕ} {Ω : Type*} (D : ℕ) (f : RandomScore n Ω) : Prop :=
  ∀ w, HasDegree D (fun G => f G w)

def ScoreMeasurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : RandomScore n Ω) : Prop :=
  ∀ i, Measurable (fun x : Graph n × Ω => f x.1 x.2 i)

def high {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 1 ≤ y i

def middle {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 1 / 2 < y i ∧ y i < 1

def rounded {n : ℕ} (G : Graph n) (y : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact (high y).filter fun i => ∀ j ∈ high y, i ≠ j → G.Adj i j

def success {n : ℕ} (G : Graph n) (y : Fin n → ℝ) (s : ℕ) (τ : ℝ) : Prop :=
  s ≤ (rounded G y).card ∧
    (((high y \ rounded G y).card + (middle y).card : ℕ) : ℝ) ≤ τ * s

@[simp] theorem mem_rounded {n : ℕ} {G : Graph n} {y : Fin n → ℝ} {i : Fin n} :
    i ∈ rounded G y ↔ i ∈ high y ∧ ∀ j ∈ high y, i ≠ j → G.Adj i j := by
  classical
  simp [rounded]

theorem rounded_isClique {n : ℕ} (G : Graph n) (y : Fin n → ℝ) :
    G.IsClique (rounded G y : Set (Fin n)) := by
  intro i hi j hj hij
  exact (mem_rounded.mp hi).2 j (mem_rounded.mp hj).1 hij

/-- Scores which are one on a clique and nonpositive elsewhere round exactly
to that clique. This is the output guarantee supplied by the upper bound. -/
theorem success_of_clique_scores {n s : ℕ} {G : Graph n} {y : Fin n → ℝ}
    {S : Finset (Fin n)} (hS : G.IsClique (S : Set (Fin n))) (hs : s ≤ S.card)
    (hin : ∀ i ∈ S, y i = 1) (hout : ∀ i ∉ S, y i ≤ 0) :
    success G y s 0 := by
  classical
  have high_eq : high y = S := by
    ext i
    simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra h
      linarith [hout i h]
    · intro hi
      simp [hin i hi]
  have mid_eq : middle y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    by_cases hS' : i ∈ S
    · linarith [hin i hS', h.2]
    · linarith [hout i hS', h.1]
  have round_eq : rounded G y = S := by
    ext i
    rw [mem_rounded, high_eq]
    exact ⟨And.left, fun hi => ⟨hi, fun j hj hij => hS hi hj hij⟩⟩
  simpa [success, high_eq, mid_eq, round_eq] using hs

def jointLaw (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (ν : Measure Ω) : Measure (Graph n × Ω) :=
  (SimpleGraph.binomialRandom (Fin n) p).prod ν

def energy {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i)^2

/-- The extended integral retains the value infinity for divergent budgets. -/
def meanEnergy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (ν : Measure Ω) (f : RandomScore n Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (energy (f x.1 x.2)) ∂jointLaw n p ν

def successProb {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (ν : Measure Ω) (f : RandomScore n Ω) (s : ℕ) (τ : ℝ) : ℝ :=
  (jointLaw n p ν).real {x | success x.1 (f x.1 x.2) s τ}

def deterministic {n : ℕ} (f : Score n) : RandomScore n Unit := fun G _ => f G

/-- On a graph every monomial evaluates to the product over its distinct edges. -/
theorem eval_eq_squarefreeSum {n : ℕ} (G : Graph n) (P : MvPolynomial (Edge n) ℝ) :
    MvPolynomial.eval (edgeValue G) P =
      ∑ a ∈ P.support, P.coeff a * ∏ e ∈ a.support, edgeValue G e := by
  classical
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  have hn : a e ≠ 0 := Finsupp.mem_support_iff.mp he
  by_cases h : e.1 ∈ G.edgeSet <;> simp [edgeValue, h, hn]

/-- No squarefree term created by deleting repetitions exceeds the original degree. -/
theorem support_card_le_totalDegree {n : ℕ} {P : MvPolynomial (Edge n) ℝ}
    {a : Edge n →₀ ℕ} (ha : a ∈ P.support) : a.support.card ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (MvPolynomial.le_totalDegree ha)
  change a.support.card ≤ ∑ e ∈ a.support, a e
  calc
    a.support.card = ∑ _e ∈ a.support, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)

theorem measurableSet_success {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : RandomScore n Ω} (hf : ScoreMeasurable f) (s : ℕ) (τ : ℝ) :
    MeasurableSet {x : Graph n × Ω | success x.1 (f x.1 x.2) s τ} := by
  classical
  let Y (x : Graph n × Ω) := f x.1 x.2
  have hhigh (i : Fin n) : Measurable (fun x => i ∈ high (Y x)) := by
    simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (hf i))
  have hm : Measurable (fun x => middle (Y x)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Measurable.and
    · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hf i))
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hf i) measurable_const)
  have hr : Measurable (fun x => rounded x.1 (Y x)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_rounded]
    refine (hhigh i).and (Measurable.forall fun j => (hhigh j).imp ?_)
    exact measurable_const.imp (((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp SimpleGraph.measurable_adj)).comp measurable_fst)
  let test (t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : Prop :=
    s ≤ t.2.2.card ∧ (((t.1 \ t.2.2).card + t.2.1.card : ℕ) : ℝ) ≤ τ * s
  exact ((measurable_of_finite test).comp ((measurable_finset_iff.mpr hhigh).prodMk
      (hm.prodMk hr))).setOf

instance {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {p : unitInterval}
    {ν : Measure Ω} [IsProbabilityMeasure ν] : IsProbabilityMeasure (jointLaw n p ν) := by
  unfold jointLaw
  infer_instance

theorem energy_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ energy y :=
  Finset.sum_nonneg fun i _ => sq_nonneg (y i)

theorem successProb_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : RandomScore n Ω) (s : ℕ) (τ : ℝ) :
    successProb p ν f s τ ≤ 1 := by
  exact measureReal_le_one

end CliqueSearch
