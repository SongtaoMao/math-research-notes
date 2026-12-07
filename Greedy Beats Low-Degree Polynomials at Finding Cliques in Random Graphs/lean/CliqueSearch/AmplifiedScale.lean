import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite probability estimates after block amplification. -/
namespace CliqueSearch
open scoped BigOperators

/-- Absorb the success probability on the right of the amplified energy
estimate. This also covers small output sizes where that absorption alone
would give no information. Here `E` stands for the degree times the energy. -/
theorem amplified_scale_bound {η k C E : ℝ}
    (hη : 0 ≤ η) (hprob : η ≤ 1) (hk : 1 ≤ k) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : η * k ^ 3 ≤ C * (η + 4 * E + 4 * k ^ 2)) :
    η ≤ (8 * C + 1) * (E / k ^ 3 + 1 / k) := by
  have hkpos : 0 < k := by linarith
  have hk3 : 0 < k ^ 3 := by positivity
  have scaled : η * k ^ 3 ≤ (8 * C + 1) * (E + k ^ 2) := by
    by_cases hlarge : 2 * C ≤ k ^ 3
    · have hhalf := mul_le_mul_of_nonneg_left hlarge hη
      nlinarith
    · have hsmall := mul_le_mul_of_nonneg_right hprob hk3.le
      have hsq : 1 ≤ k ^ 2 := by nlinarith [sq_nonneg (k-1)]
      have hmajor := mul_le_mul_of_nonneg_left (show 1 ≤ E + k ^ 2 by linarith)
        (show 0 ≤ 8 * C + 1 by linarith)
      nlinarith
  calc
    η ≤ ((8 * C + 1) * (E + k ^ 2)) / k ^ 3 := (le_div_iff₀ hk3).mpr scaled
    _ = _ := by field_simp

/-- Sum the single-scale bounds over all nonempty output-size ranges.
The energy terms decay as 1/8 per range and the error terms as 1/2. -/
theorem sum_amplified_scales (N : ℕ) (mass : ℕ → ℝ) {π A s K : ℝ}
    (hs : 0 < s) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcover : π ≤ ∑ j ∈ Finset.range N, mass j)
    (hscale : ∀ j ∈ Finset.range N,
      mass j ≤ K * (A * s / ((2 : ℝ)^j * s)^3 + 1 / ((2 : ℝ)^j * s))) :
    π ≤ 2 * K * (A / s^2 + 1 / s) := by
  have per (j : ℕ) (hj : j ∈ Finset.range N) :
      mass j ≤ (K * (A / s^2 + 1 / s)) * (1/2 : ℝ)^j := by
    let z : ℝ := 2^j
    have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
    have hzpos : 0 < z := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z * (z+1) by positivity)
    have hz3 : z ≤ z^3 := by nlinarith only [hprod]
    have he : A * s / (z*s)^3 ≤ A / s^2 / z := by
      have hdiv := div_le_div_of_nonneg_left (div_nonneg hA (sq_nonneg s)) hzpos hz3
      calc
        _ = A / s^2 / z^3 := by field_simp
        _ ≤ _ := hdiv
    have heq : (1/2 : ℝ)^j = 1/z := by simp [z]
    apply (hscale j hj).trans
    rw [heq]
    change K * (A * s / (z*s)^3 + 1/(z*s)) ≤ _
    calc
      _ ≤ K * (A / s^2 / z + 1/(z*s)) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring
  have hsum : (∑ j ∈ Finset.range N, (1/2 : ℝ)^j) ≤ 2 := sum_geometric_two_le N
  apply hcover.trans
  calc
    _ ≤ ∑ j ∈ Finset.range N, (K * (A / s^2 + 1 / s)) * (1/2 : ℝ)^j :=
      Finset.sum_le_sum per
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (K * (A / s^2 + 1 / s)) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end CliqueSearch
