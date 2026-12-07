import CliqueSearch.Model
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Error tolerance for the truncated clique count, and the uniqueness estimate. -/

namespace CliqueSearch.FourierTruncation
open scoped BigOperators
open MeasureTheory
noncomputable section

/-- Squared error at most 1/16 from a clique indicator suffices for exact
rounding after rescaling by 4/3, including at the threshold endpoints. -/
theorem rounded_truncation {n : ℕ} (G : Graph n) (S : Finset (Fin n))
    (hS : G.IsClique (S : Set (Fin n))) (z : Fin n → ℝ)
    (err : ∑ i, ((if i ∈ S then (1 : ℝ) else 0) - z i)^2 ≤ 1/16) :
    let f := fun i => (4/3 : ℝ) * z i
    rounded G f = S ∧ middle f = ∅ ∧ success G f S.card 0 := by
  classical
  let f := fun i => (4/3 : ℝ) * z i
  have small (i) : ((if i ∈ S then (1 : ℝ) else 0) - z i)^2 ≤ 1/16 :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg
      ((if j ∈ S then (1:ℝ) else 0) - z j)) (Finset.mem_univ i)).trans err
  have hin (i) (hi : i ∈ S) : 1 ≤ f i := by
    have h := small i
    simp [hi] at h
    dsimp [f]
    nlinarith [sq_nonneg ((1-z i) - 1/4)]
  have hout (i) (hi : i ∉ S) : f i ≤ 1/2 := by
    have h := small i
    simp [hi] at h
    dsimp [f]
    nlinarith [sq_nonneg (z i-1/4)]
  have high_eq : high f = S := by
    ext i
    simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => by by_contra h; linarith [hout i h], hin i⟩
  have middle_eq : middle f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨lo,hi'⟩ := (Finset.mem_filter.mp hi).2
    by_cases h : i ∈ S
    · linarith [hin i h]
    · linarith [hout i h]
  have rounded_eq : rounded G f = S := by
    ext i
    rw [mem_rounded,high_eq]
    exact ⟨And.left, fun hi => ⟨hi, fun j hj hne => hS hi hj hne⟩⟩
  change rounded G f = S ∧ middle f = ∅ ∧ success G f S.card 0
  exact ⟨rounded_eq,middle_eq,by simp [success,high_eq,rounded_eq,middle_eq]⟩

/-- Counting the unique clique by the first two factorial moments. -/
theorem unique_count_bound (k : ℕ) :
    (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) ≤ if k = 1 then 1 else 0 := by
  rcases k with _ | k
  · norm_num
  rcases k with _ | k
  · norm_num
  · simp only [Nat.cast_add, Nat.cast_one,
      Nat.reduceEqDiff, if_false]
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

end
end CliqueSearch.FourierTruncation
