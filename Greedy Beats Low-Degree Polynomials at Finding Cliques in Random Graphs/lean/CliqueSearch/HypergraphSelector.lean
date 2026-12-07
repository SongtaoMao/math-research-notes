import CliqueSearch.HypergraphLaw
import CliqueSearch.Upper
import Mathlib.Data.Fintype.BigOperators

/-! Polynomial scores for choosing representatives of groups in the last part.
A hyperedge is indexed by its last vertex and the tuple of its other vertices. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory MvPolynomial
open scoped BigOperators

def bitValue {E V : Type*} (g : V → E → Bool) (ve : V × E) : ℝ :=
  if g ve.1 ve.2 then 1 else 0

def eligiblePoly {E V : Type*} (A : Finset E) (v : V) : MvPolynomial (V × E) ℝ :=
  ∏ e ∈ A, (1 - X (v,e))

theorem eligiblePoly_degree {E V : Type*} (A : Finset E) (v : V) :
    (eligiblePoly A v).totalDegree ≤ A.card := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _e ∈ A, 1 := by
      exact Finset.sum_le_sum fun e _ => (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

theorem eval_eligiblePoly {E V : Type*} (A : Finset E) (v : V) (g : V → E → Bool) :
    eval (bitValue g) (eligiblePoly A v) = (absentOn A).indicator (fun _ => (1:ℝ)) (g v) := by
  classical
  simp only [eligiblePoly, map_prod, map_sub, map_one, eval_X]
  by_cases h : g v ∈ absentOn A
  · rw [Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun e he => by simp [bitValue, h e he]
  · rw [Set.indicator_of_notMem h]
    simp only [absentOn, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨e,he,hb⟩ := h
    exact Finset.prod_eq_zero he (by simp [bitValue, Bool.eq_true_of_not_eq_false hb])

open Classical in
def priorPoly {E V : Type*} {m : ℕ} (A : Finset E) (vertices : Fin m → V) (t : Fin m) :
    MvPolynomial (V × E) ℝ :=
  ∑ j ∈ Finset.Iio t, eligiblePoly A (vertices j)

/-- A polynomial score for the vertex in slot `t` of one ordered group. -/
def lastPartScore {E V : Type*} {m : ℕ} (A : Finset E) (vertices : Fin m → V)
    (rate : ℝ) (t : Fin m) : MvPolynomial (V × E) ℝ :=
  eligiblePoly A (vertices t) * weightPoly (priorPoly A vertices t) (t.val * rate)

theorem lastPartScore_degree {E V : Type*} {m : ℕ} (A : Finset E)
    (vertices : Fin m → V) (rate : ℝ) (t : Fin m) :
    (lastPartScore A vertices rate t).totalDegree ≤ 6*A.card := by
  classical
  have h := weightPoly_degree (priorPoly A vertices t) (t.val*rate)
    (h := A.card) (totalDegree_finsetSum_le fun j _ => eligiblePoly_degree A (vertices j))
  exact (totalDegree_mul _ _).trans (by have := eligiblePoly_degree A (vertices t); omega)

theorem selects_first_eligible {E V : Type*} {m : ℕ} (A : Finset E)
    (vertices : Fin m → V) (g : V → E → Bool) (rate : ℝ)
    (hex : ∃ j, g (vertices j) ∈ absentOn A) :
    ∃ t : Fin m, g (vertices t) ∈ absentOn A ∧
      eval (bitValue g) (lastPartScore A vertices rate t) = 1 ∧
      ∀ j ≠ t, eval (bitValue g) (lastPartScore A vertices rate j) ≤ 0 := by
  classical
  let S := Finset.univ.filter (fun j => g (vertices j) ∈ absentOn A)
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hex
  let t := S.min' hS
  have ht : g (vertices t) ∈ absentOn A := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hbefore (j : Fin m) (hj : j < t) : g (vertices j) ∉ absentOn A := by
    intro h
    exact hj.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hzero : eval (bitValue g) (priorPoly A vertices t) = 0 := by
    simp only [priorPoly, map_sum, eval_eligiblePoly]
    exact Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem (hbefore _ (Finset.mem_Iio.mp hj)) _)
  refine ⟨t,ht,?_,?_⟩
  · simp [lastPartScore,eval_eligiblePoly, ht, eval_weightPoly_zero _ _ _ hzero]
  · intro j hj
    by_cases h : g (vertices j) ∈ absentOn A
    · have htj : t < j := lt_of_le_of_ne
        (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) hj.symm
      have hp : 1 ≤ eval (bitValue g) (priorPoly A vertices j) := by
        simp only [priorPoly, map_sum, eval_eligiblePoly]
        have hb := Finset.single_le_sum (s := Finset.Iio j)
          (f := fun i => (absentOn A).indicator (fun _ => (1:ℝ)) (g (vertices i)))
          (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_Iio.mpr htj)
        simpa [ht] using hb
      simpa [lastPartScore,eval_eligiblePoly,h] using eval_weightPoly_nonpos
        (bitValue g) (priorPoly A vertices j) (j.val*rate) hp
    · simp [lastPartScore,eval_eligiblePoly,h]

/-- The product of the earlier part sizes really is the number of tested edges. -/
theorem partite_score_degree {r m : ℕ} {W : Fin r → Type*} {V : Type*}
    (A : ∀ i, Finset (W i)) (vertices : Fin m → V) (rate : ℝ) (t : Fin m) :
    (lastPartScore (Fintype.piFinset A) vertices rate t).totalDegree ≤
      6 * ∏ i, (A i).card := by
  simpa [Fintype.card_piFinset] using lastPartScore_degree (Fintype.piFinset A) vertices rate t

end CliqueSearch.Hypergraph
