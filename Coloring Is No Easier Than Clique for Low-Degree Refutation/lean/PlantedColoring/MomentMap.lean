import PlantedColoring.GraphLaw

import PlantedColoring.Calibration

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Labeled copies of each fixed pattern, and the moment map used to choose
the parameters. Copies are edge sets, so an automorphism does not add a term. -/
noncomputable section
open scoped BigOperators Topology
namespace PlantedColoring.MomentMap
open GraphLaw Calibration Fourier

variable {n v : ℕ}

/-- Give an unordered edge its canonical increasing order after relabeling. -/
def relabel (f : Fin v ↪ Fin n) (e : Edge (Fin v)) : Edge (Fin n) :=
  if h : f e.val.1 < f e.val.2 then ⟨(f e.val.1,f e.val.2),h⟩
  else ⟨(f e.val.2,f e.val.1),
    lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (f.injective.ne e.property.ne))⟩

def copies (n : ℕ) (pattern : Finset (Edge (Fin v))) : Finset (Finset (Edge (Fin n))) :=
  Finset.univ.image (fun f : Fin v ↪ Fin n => pattern.image (relabel f))

theorem mem_copies (pattern : Finset (Edge (Fin v))) (F : Finset (Edge (Fin n))) :
    F ∈ copies n pattern ↔ ∃ f : Fin v ↪ Fin n, pattern.image (relabel f) = F := by
  simp [copies]

variable {r : ℕ} (order : Fin r → ℕ) (pattern : (i : Fin r) → Finset (Edge (Fin (order i))))

def families (n : ℕ) (i : Fin r) := copies n (pattern i)

def clippedMoment {q : ℕ} (S : Finset (Edge (Fin n))) (β : Params r) : ℝ :=
  (∑ a : (Fin n → Fin q) × Cube (Edge (Fin n)),
      ∏ e ∈ S, clip (raw a.1 a.2 order (families order pattern n) β e)) /
    (Fintype.card ((Fin n → Fin q) × Cube (Edge (Fin n))) : ℝ)

private theorem raw_continuous {q : ℕ} (c : Fin n → Fin q) (z : Cube (Edge (Fin n)))
    (e : Edge (Fin n)) : Continuous (fun β => raw c z order (families order pattern n) β e) := by
  unfold raw
  split
  · exact continuous_const
  · fun_prop

theorem clippedMoment_continuous (q : ℕ) (S : Finset (Edge (Fin n))) :
    Continuous (clippedMoment order pattern (q := q) S) := by
  unfold clippedMoment
  apply Continuous.div_const
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetProd
  intro e _
  exact continuous_const.max (continuous_const.min (raw_continuous order pattern a.1 a.2 e))

/-- Evaluate the scaled clipped moments on one labeled representative of each type. -/
def normalized (q : ℕ) (sample : Fin r → Finset (Edge (Fin n))) (β : Params r) : Params r :=
  fun i => (q:ℝ)^(order i - 1) * clippedMoment order pattern (q := q) (sample i) β

theorem normalized_continuous (q : ℕ) (sample : Fin r → Finset (Edge (Fin n))) :
    Continuous (normalized order pattern q sample) :=
  continuous_pi fun i => continuous_const.mul (clippedMoment_continuous order pattern q (sample i))

/-- Translate a zero of the normalized map back into actual moments of the
planted graph, with the terminal switch already included. -/
theorem zero_gives_moments (q : ℕ) [NeZero q] (S : Fin r → Finset (Edge (Fin n)))
    (β : Params r) (hβ : normalized order pattern q S β = 0) :
    ∀ i, moment (planted q order (families order pattern n) β) (S i) = 0 := by
  intro i
  have h : (q:ℝ)^(order i-1) * clippedMoment order pattern (q := q) (S i) β = 0 :=
    congrFun hβ i
  have h' : clippedMoment order pattern (q := q) (S i) β = 0 :=
    (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  rw [planted_moment]
  split
  · exact h'
  · rfl

/-- If the specific normalized map lies within one of its triangular limit
on the inverse cube, one common parameter vector kills every listed moment. -/
theorem calibration_for_planted (q : ℕ) [NeZero q] (S : Fin r → Finset (Edge (Fin n)))
    (rows : Rows r) (hclose : ∀ y ∈ cube r, ∀ i, |y i -
      normalized order pattern q S ((limitMap rows).symm y) i| ≤ 1) :
    ∃ β ∈ (limitMap rows).symm '' cube r,
      ∀ i, moment (planted q order (families order pattern n) β) (S i) = 0 := by
  obtain ⟨β,hbox,hβ⟩ := zero_of_close _ _ (normalized_continuous order pattern q S) hclose
  exact ⟨β,hbox,zero_gives_moments order pattern q S β hβ⟩

end PlantedColoring.MomentMap
