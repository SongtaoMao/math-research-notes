import CliqueSearch.FourierTruncationTail
import Mathlib.Algebra.Order.Floor.Ring

namespace CliqueSearch.FourierTruncation
noncomputable section

/-- The degree in the fixed-probability construction. -/
def cutoffDegree (t s : ℕ) : ℕ :=
  ⌈(t:ℝ)/2 + Real.sqrt ((t:ℝ) * Real.log s)⌉₊

theorem cutoff_parameters {t s : ℕ} (ht : 0 < t) (hs : 1 ≤ s) :
    (t:ℝ)/2 ≤ cutoffDegree t s ∧
      Real.exp (-2 * ((cutoffDegree t s:ℝ) - t/2)^2/t) ≤ (s:ℝ)⁻¹^2 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hspos : 0 < (s:ℝ) := by linarith
  have hl := Real.log_nonneg hs'
  have hd : (t:ℝ)/2 + Real.sqrt ((t:ℝ)*Real.log s) ≤ (cutoffDegree t s : ℝ) := Nat.le_ceil _
  have hg : Real.sqrt ((t:ℝ)*Real.log s) ≤ (cutoffDegree t s : ℝ) - (t:ℝ)/2 := by linarith
  have hd0 : (t:ℝ)/2 ≤ (cutoffDegree t s : ℝ) := by linarith [Real.sqrt_nonneg ((t:ℝ)*Real.log s)]
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((t:ℝ)*Real.log s)] :
    -((cutoffDegree t s : ℝ) - (t:ℝ)/2) ≤ Real.sqrt ((t:ℝ)*Real.log s)) hg
  rw [Real.sq_sqrt (mul_nonneg ht'.le hl)] at hsq
  have hexp : -2 * ((cutoffDegree t s : ℝ) - t/2)^2 / t ≤ -(2 * Real.log s) := by
    apply (div_le_iff₀ ht').mpr
    linarith
  refine ⟨hd0, (Real.exp_le_exp.mpr hexp).trans_eq ?_⟩
  rw [Real.exp_neg,show 2 * Real.log s = Real.log s + Real.log s by ring,
    Real.exp_add, Real.exp_log hspos]
  ring

theorem cutoff_tail {E : Type*} (S : Finset E) {t s : ℕ} (ht : 0 < t)
    (hs : 1 ≤ s) (hS : S.card ≤ t) :
    ((S.powerset.filter (fun A => cutoffDegree t s < A.card)).card : ℝ) ≤
      2 ^ S.card / (s : ℝ)^2 := by
  obtain ⟨hd,he⟩ := cutoff_parameters ht hs
  refine (subset_tail S _ t ht hS hd).trans ?_
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^S.card by positivity)

end
end CliqueSearch.FourierTruncation
