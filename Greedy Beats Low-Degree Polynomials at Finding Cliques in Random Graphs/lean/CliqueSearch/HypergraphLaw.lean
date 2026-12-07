import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent hyperedges. In the partite model, a column is the array
of edges ending in one vertex of the last part. For fixed subsets in the
other parts, the tested coordinates form their Cartesian product. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Independent Bernoulli edge indicators, on any finite family of admissible edges. -/
abbrev edgeLaw (E : Type*) [Fintype E] (p : unitInterval) : Measure (E → Bool) :=
  Measure.pi fun _ : E => bernoulliMeasure true false p

/-- A column (or hypergraph) is empty on the specified edge set. -/
def absentOn {E : Type*} (A : Finset E) : Set (E → Bool) :=
  {g | ∀ e ∈ A, g e = false}

theorem prob_absentOn {E : Type*} [Fintype E] (p : unitInterval) (A : Finset E) :
    (edgeLaw E p).real (absentOn A) = (1 - (p : ℝ)) ^ A.card := by
  classical
  have hset : absentOn A = Set.pi (↑A : Set E) (fun _ => {false}) := by
    ext g
    simp [absentOn, Set.mem_pi]
  rw [hset, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp

/-- Slice-product construction of the binomial partite hypergraph. With
`E = (j : Fin (r-1)) → Fin n`, edges have one endpoint in every part. -/
abbrev partiteLaw (V E : Type*) [Fintype V] [Fintype E] (p : unitInterval) :
    Measure (V → E → Bool) :=
  Measure.pi fun _ : V => edgeLaw E p

/-- The exact probability that a group has no eligible last vertex. -/
theorem group_failure {V E : Type*} [Fintype V] [Fintype E] (p : unitInterval)
    (A : Finset E) (B : Finset V) :
    (partiteLaw V E p).real {g | ∀ v ∈ B, g v ∉ absentOn A} =
      (1 - (1 - (p : ℝ)) ^ A.card) ^ B.card := by
  classical
  have hset : {g : V → E → Bool | ∀ v ∈ B, g v ∉ absentOn A} =
      Set.pi (↑B : Set V) (fun _ => (absentOn A)ᶜ) := by
    ext g
    simp [Set.mem_pi]
  have hprob : (edgeLaw E p).real (absentOn A)ᶜ = 1 - (1 - (p:ℝ))^A.card := by
    rw [probReal_compl_eq_one_sub (absentOn A).toFinite.measurableSet, prob_absentOn]
  rw [hset, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simpa [← measureReal_def] using congrArg (fun z : ℝ => z ^ B.card) hprob

/-- Every group contains an eligible vertex. No disjointness is needed for
this union bound; it is needed later to obtain distinct representatives. -/
theorem all_groups_success {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
    (p : unitInterval) (A : Finset E) (B : I → Finset V)
    (m : ℕ) (hm : ∀ i, (B i).card = m) :
    1 - Fintype.card I * Real.exp (-(m : ℝ) * (1 - (p:ℝ))^A.card) ≤
      (partiteLaw V E p).real {g | ∀ i, ∃ v ∈ B i, g v ∈ absentOn A} := by
  classical
  let μ := partiteLaw V E p
  let bad := fun i : I => {g : V → E → Bool | ∀ v ∈ B i, g v ∉ absentOn A}
  let q := (1 - (p : ℝ)) ^ A.card
  have hq : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
  have hpow : (1-q)^m ≤ Real.exp (-(m:ℝ)*q) := by
    rw [show -(m:ℝ)*q = (m:ℝ)*(-q) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hq) (by linarith [Real.add_one_le_exp (-q)]) _
  have hf (i : I) : μ.real (bad i) ≤ Real.exp (-(m:ℝ)*q) := by
    simpa [μ,bad,group_failure,hm,q] using hpow
  have eq : {g : V → E → Bool | ∀ i, ∃ v ∈ B i, g v ∈ absentOn A} =
      (⋃ i ∈ (Finset.univ : Finset I), bad i)ᶜ := by
    ext g
    simp [bad]
  rw [eq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  apply sub_le_sub_left
  exact (measureReal_biUnion_finset_le _ _).trans (by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hf i))

end CliqueSearch.Hypergraph
