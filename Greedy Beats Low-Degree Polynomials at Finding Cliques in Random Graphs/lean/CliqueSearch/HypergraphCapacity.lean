import CliqueSearch.HypergraphLaw
import Mathlib.Data.Finset.Powerset

/-! Finite first moment bounds for independent subsets of a prescribed
label set. These apply to the binomial hypergraph on *all* vertices. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory
open scoped BigOperators

abbrev UniformEdge (V : Type*) (r : ℕ) := {e : Finset V // e.card = r}

def inducedEdges {V : Type*} (S : Finset V) (r : ℕ) : Finset (UniformEdge V r) :=
  (S.powersetCard r).subtype (fun e => e.card = r)

@[simp] theorem card_inducedEdges {V : Type*} (S : Finset V) (r : ℕ) :
    (inducedEdges S r).card = S.card.choose r := by
  classical
  rw [inducedEdges, Finset.card_subtype, Finset.filter_true_of_mem
    (fun e he => (Finset.mem_powersetCard.mp he).2), Finset.card_powersetCard]

/-- The exact probability that one fixed set is independent. -/
theorem independent_set_probability {V : Type*} [Fintype V] (r : ℕ) (p : unitInterval)
    (S : Finset V) :
    (edgeLaw (UniformEdge V r) p).real (absentOn (inducedEdges S r)) =
      (1 - (p:ℝ)) ^ (S.card.choose r) := by
  rw [prob_absentOn, card_inducedEdges]

/-- The first moment estimate for existence of an independent `t`-subset in `B`. -/
theorem uniform_independent_tail {V : Type*} [Fintype V] (r t : ℕ) (p : unitInterval)
    (B : Finset V) :
    (edgeLaw (UniformEdge V r) p).real
        {g | ∃ S ∈ B.powersetCard t, g ∈ absentOn (inducedEdges S r)} ≤
      B.card.choose t * (1 - (p:ℝ)) ^ t.choose r := by
  classical
  let μ := edgeLaw (UniformEdge V r) p
  have eq : {g | ∃ S ∈ B.powersetCard t, g ∈ absentOn (inducedEdges S r)} =
      ⋃ S ∈ B.powersetCard t, absentOn (inducedEdges S r) := by ext; simp
  rw [eq]
  apply (measureReal_biUnion_finset_le (μ := μ) _ _).trans_eq
  calc
    _ = ∑ _S ∈ B.powersetCard t, (1 - (p:ℝ)) ^ t.choose r := by
      exact Finset.sum_congr rfl fun S hS => by
        rw [independent_set_probability, (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp

/-- Probability that the complete product of prescribed part-sets spans no edge. -/
theorem partite_independent_probability {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] (p : unitInterval) (A : ∀ i, Finset (V i)) :
    (edgeLaw (∀ i, V i) p).real (absentOn (Fintype.piFinset A)) =
      (1 - (p:ℝ)) ^ ∏ i, (A i).card := by
  rw [prob_absentOn, Fintype.card_piFinset]

/-- First moment bound with prescribed occupancy in every part. -/
theorem partite_independent_tail {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] (p : unitInterval) (B : ∀ i, Finset (V i)) (k : I → ℕ) :
    (edgeLaw (∀ i, V i) p).real
      {g | ∃ A ∈ Fintype.piFinset (fun i => (B i).powersetCard (k i)),
        g ∈ absentOn (Fintype.piFinset A)} ≤
      (∏ i, ((B i).card.choose (k i) : ℝ)) * (1 - (p:ℝ)) ^ ∏ i, k i := by
  classical
  let S := Fintype.piFinset fun i => (B i).powersetCard (k i)
  let μ := edgeLaw (∀ i, V i) p
  have eq : {g | ∃ A ∈ S, g ∈ absentOn (Fintype.piFinset A)} =
      ⋃ A ∈ S, absentOn (Fintype.piFinset A) := by ext; simp
  rw [show {g | ∃ A ∈ Fintype.piFinset (fun i => (B i).powersetCard (k i)),
      g ∈ absentOn (Fintype.piFinset A)} = _ from eq]
  apply (measureReal_biUnion_finset_le (μ := μ) _ _).trans_eq
  calc
    _ = ∑ _A ∈ S, (1 - (p:ℝ)) ^ ∏ i, k i := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [partite_independent_probability]
      have hc (i) : (A i).card = k i := (Finset.mem_powersetCard.mp
        (Fintype.mem_piFinset.mp hA i)).2
      simp_rw [hc]
    _ = _ := by simp [S,Fintype.card_piFinset]

end CliqueSearch.Hypergraph
