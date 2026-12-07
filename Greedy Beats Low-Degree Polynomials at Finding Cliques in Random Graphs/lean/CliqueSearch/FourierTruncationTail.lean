import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fair-coin tail needed for the common Fourier support of two clique indicators. -/

namespace CliqueSearch.FourierTruncation
open scoped BigOperators
open Real

variable {E : Type*}

private theorem exponential_sum (S : Finset E) (x : ℝ) :
    ∑ A ∈ S.powerset, Real.exp (x * A.card) = (1 + Real.exp x) ^ S.card := by
  rw [← Finset.prod_const (s := S) (b := 1 + Real.exp x), Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.prod_const, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem fair_mgf (x : ℝ) :
    1 + Real.exp x ≤ 2 * Real.exp (x / 2 + x ^ 2 / 8) := by
  have hi := Real.cosh_le_exp_half_sq (x/2)
  have hid : 1 + Real.exp x = 2 * Real.exp (x/2) * Real.cosh (x/2) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (x/2) * Real.exp (x/2) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  rw [hid, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert hi using 1
  congr 1
  ring

/-- For any common edge set of at most t pairs, the fraction of subsets with
more than D edges has the same Hoeffding upper bound as for t fair bits. -/
theorem subset_tail (S : Finset E) (D t : ℕ) (ht : 0 < t) (hSt : S.card ≤ t)
    (hD : (t : ℝ)/2 ≤ D) :
    ((S.powerset.filter (fun A => D < A.card)).card : ℝ) ≤
      2 ^ S.card * Real.exp (-2 * ((D : ℝ) - t/2)^2 / t) := by
  let x := 4 * ((D : ℝ) - t/2) / t
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hx : 0 ≤ x := by exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hD)) ht'.le
  let B := S.powerset.filter (fun A => D < A.card)
  have hm : (B.card : ℝ) * Real.exp (x*D) ≤ (1 + Real.exp x)^S.card := by
    rw [← exponential_sum]
    calc
      _ = ∑ _ ∈ B, Real.exp (x*D) := by simp [nsmul_eq_mul]
      _ ≤ ∑ A ∈ B, Real.exp (x*A.card) := Finset.sum_le_sum fun A hA =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast
          (Finset.mem_filter.mp hA).2.le) hx)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + Real.exp x by positivity) (fair_mgf x) S.card
  have hcoef : 0 ≤ x/2 + x^2/8 := by positivity
  have hbound : ((S.card : ℝ)*(x/2+x^2/8)) ≤ t*(x/2+x^2/8) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hSt) hcoef
  have hres := hm.trans hpow
  rw [mul_pow, ← Real.exp_nat_mul] at hres
  have hlast := hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound)
    (by positivity : 0 ≤ (2 : ℝ)^S.card))
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (x*D))).mp
  change (B.card : ℝ) * _ ≤ _
  rw [mul_assoc, ← Real.exp_add]
  have he : -2 * ((D : ℝ) - t/2)^2 / t + x*D = t*(x/2+x^2/8) := by
    dsimp [x]; field_simp; ring
  rwa [he]

end CliqueSearch.FourierTruncation
