import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The last, deterministic steps of the lower bound in Theorem 1.1. -/

open scoped BigOperators

namespace CliqueSearch

/-- The sum of two geometric series in the dyadic decomposition costs at most
this absolute factor. -/
noncomputable def dyadicConstant : ℝ :=
  max 2 (1 - (2 : ℝ) ^ (-(1/3) : ℝ))⁻¹

private theorem rescale_cube_root (A s : ℝ) (hA : 0 ≤ A) (hs : 0 < s) :
    (A * s) ^ (1/3 : ℝ) / s = (A / s^2) ^ (1/3 : ℝ) := by
  rw [Real.mul_rpow hA hs.le, Real.div_rpow hA (sq_nonneg s),
      ← Real.rpow_natCast_mul hs.le]
  have h : s ^ (1/3 : ℝ) * s ^ ((2 : ℕ) * (1/3 : ℝ)) = s := by
    rw [← Real.rpow_add hs]
    norm_num
  have hpos : 0 < s ^ ((2 : ℕ) * (1/3 : ℝ)) := Real.rpow_pos_of_pos hs _
  apply (div_eq_div_iff hs.ne' hpos.ne').2
  calc
    _ = A ^ (1/3 : ℝ) * (s ^ (1/3 : ℝ) * s ^ ((2 : ℕ) * (1/3 : ℝ))) := by ring
    _ = _ := by rw [h]

/-- The dyadic summation in the last line of the lower-bound proof.
Here `A = Γ D`, `mass j` is the success probability in size range
`[2^j s, 2^(j+1) s)`, and empty ranges may be dropped. -/
theorem lower_of_dyadic_bounds (N : ℕ) (mass : ℕ → ℝ) (success A s C : ℝ)
    (hs : 0 < s) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcover : success ≤ ∑ j ∈ Finset.range N, mass j)
    (hscale : ∀ j ∈ Finset.range N, mass j ≤
        C * ((A * s) ^ (1/3 : ℝ) / (2^j * s) + (2^j * s) ^ (-(1/3) : ℝ))) :
    success ≤ C * dyadicConstant * ((A / s^2) ^ (1/3 : ℝ) + s ^ (-(1/3) : ℝ)) := by
  let r : ℝ := (2 : ℝ) ^ (-(1/3) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg : (∑ j ∈ Finset.range N, r ^ j) ≤ (1-r)⁻¹ := by
    rw [Finset.range_eq_Ico]
    simpa only [pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr.le hr')
  let x := (A / s^2) ^ (1/3 : ℝ)
  let y := s ^ (-(1/3) : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (div_nonneg hA (sq_nonneg _)) _
  have hy : 0 ≤ y := (Real.rpow_pos_of_pos hs _).le
  have hterm (j : ℕ) : (A * s) ^ (1/3 : ℝ) / (2^j * s) + (2^j * s) ^ (-(1/3) : ℝ) =
      x * (1/2 : ℝ)^j + y * r^j := by
    have hp : ((2 : ℝ)^j) ^ (-(1/3) : ℝ) = r^j := by
      dsimp [r]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num)]
    rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)^j) hs.le, hp]
    change _ = (A / s^2) ^ (1/3 : ℝ) * (1/2 : ℝ)^j + s ^ (-(1/3) : ℝ) * r^j
    rw [← rescale_cube_root A s hA hs]
    have hhalf : (1/2 : ℝ)^j = ((2 : ℝ)^j)⁻¹ := by rw [one_div, inv_pow]
    rw [hhalf]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    success ≤ ∑ j ∈ Finset.range N, mass j := hcover
    _ ≤ ∑ j ∈ Finset.range N, C * (x * (1/2 : ℝ)^j + y * r^j) := by
      exact Finset.sum_le_sum fun j hj => (hscale j hj).trans_eq (by rw [hterm])
    _ = C * (x * (∑ j ∈ Finset.range N, (1/2 : ℝ)^j) +
               y * (∑ j ∈ Finset.range N, r^j)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C * (x * dyadicConstant + y * dyadicConstant) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((sum_geometric_two_le N).trans (le_max_left _ _)) hx)
        (mul_le_mul_of_nonneg_left (hg.trans (le_max_right _ _)) hy)
    _ = _ := by dsimp [x, y]; ring


/-- A test of the Euclidean projection inequality at the rounded clique.
`T` can be the union of the high and intermediate score vertices. -/
theorem projection_deficit {V : Type*} [Fintype V] [DecidableEq V]
    (I T : Finset V) (v g : V → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hon : ∀ i ∈ I, v i = 1)
    (hoff : ∀ i ∉ T, v i = 0)
    (hproj : ∑ i, (v i - g i) * ((if i ∈ I then 1 else 0) - g i) ≤ 0) :
    ∑ i ∈ I, (1 - g i)^2 ≤ ((T \ I).card : ℝ) / 4 := by
  classical
  have hpoint (i : V) :
      (if i ∈ I then (1-g i)^2 else 0) - (if i ∈ T \ I then (1/4 : ℝ) else 0)
      ≤ (v i-g i) * ((if i ∈ I then 1 else 0) - g i) := by
    by_cases hi : i ∈ I
    · simp [hi, hon i hi, pow_two]
    · by_cases ht : i ∈ T
      · simp [hi, ht]
        nlinarith [sq_nonneg (g i - v i / 2),
          mul_nonneg (sub_nonneg.mpr (hv i).2) (by linarith [(hv i).1] : 0 ≤ 1 + v i)]
      · simpa [hi, ht, hoff i ht] using mul_self_nonneg (g i)
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)).trans hproj
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul] at hsum
  linarith

/-- Bound the number of rounded vertices below a threshold by the squared deficit. -/
theorem card_below_of_deficit {V : Type*} [DecidableEq V] (I : Finset V)
    (g : V → ℝ) {b E : ℝ} (hb : b < 1)
    (hloss : ∑ i ∈ I, (1-g i)^2 ≤ E) :
    ((I.filter fun i => g i < b).card : ℝ) ≤ E / (1-b)^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb))).2
  calc
    _ = ∑ i ∈ I.filter (fun i => g i < b), (1-b)^2 := by simp
    _ ≤ ∑ i ∈ I.filter (fun i => g i < b), (1-g i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (sub_nonneg.mpr hb.le)
        (sub_le_sub_left (Finset.mem_filter.mp hi).2.le 1) 2
    _ ≤ ∑ i ∈ I, (1-g i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ _ := hloss


/-- Taking `b=(3-τ)/4` gives a strictly positive fraction of surviving
coordinates for every allowed tolerance, including `τ=0`. -/
theorem threshold_of_tolerance {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    ∃ b : ℝ, 1/2 < b ∧ b < 1 ∧ 0 < 1 - τ / (4 * (1-b)^2) := by
  refine ⟨(3-τ)/4, by linarith, by linarith, ?_⟩
  have hb : 0 < 1-(3-τ)/4 := by linarith
  apply sub_pos.mpr
  apply (div_lt_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hb))).2
  nlinarith [sq_pos_of_pos (sub_pos.mpr hτ₁)]

/-- Projected coordinates above `b`, on a successful dyadic event. -/
theorem large_coords_of_projection {V : Type*} [Fintype V] [DecidableEq V]
    (I T : Finset V) (v g : V → ℝ) {s k τ b : ℝ}
    (hs : s ≤ k) (hk : k ≤ (I.card : ℝ))
    (hτ : 0 ≤ τ) (hb : b < 1) (herrors : ((T \ I).card : ℝ) ≤ τ*s)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hon : ∀ i ∈ I, v i = 1)
    (hoff : ∀ i ∉ T, v i = 0)
    (hproj : ∑ i, (v i - g i) * ((if i ∈ I then 1 else 0) - g i) ≤ 0) :
    (1-τ/(4*(1-b)^2))*k ≤ ((I.filter fun i => b ≤ g i).card : ℝ) := by
  classical
  have hloss := (projection_deficit I T v g hv hon hoff hproj).trans
    (div_le_div_of_nonneg_right herrors (by norm_num : (0:ℝ) ≤ 4))
  have hbad := card_below_of_deficit I g hb hloss
  have hc : (I.filter (fun i => g i < b)).card + (I.filter (fun i => b ≤ g i)).card = I.card := by
    simpa only [not_lt] using (Finset.card_filter_add_card_filter_not (s := I) (fun i => g i < b))
  have hc' : ((I.filter (fun i => g i < b)).card : ℝ) +
      ((I.filter (fun i => b ≤ g i)).card : ℝ) = (I.card : ℝ) := by exact_mod_cast hc
  have hmul : τ/(4*(1-b)^2)*s ≤ τ/(4*(1-b)^2)*k :=
    mul_le_mul_of_nonneg_left hs (div_nonneg hτ (by positivity))
  have heq : τ*s/4/(1-b)^2 = τ/(4*(1-b)^2)*s := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq] at hbad
  linarith

/-- Equations (15) and Theorem 2.3 yield the estimate for a single scale.
The hypothesis `hK` counts successful outputs at that scale and `hcubic`
is the cubic influence inequality applied to the projected scores. -/
theorem scale_bound_of_cubic {mass K energy A s k c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hk : 1 ≤ k) (hA : 0 ≤ A*s)
    (henergy : 0 ≤ energy) (hbudget : energy ≤ 4*(A*s+k^2))
    (hK : c*k*mass ≤ K) (hcubic : K ≤ C*(1+energy)^(1/3 : ℝ)) :
    mass ≤ C*5^(1/3 : ℝ)/c * ((A*s)^(1/3 : ℝ)/k + k^(-(1/3) : ℝ)) := by
  have hkpos : 0 < k := by linarith
  have hi : 1+energy ≤ 5*(A*s+k^2) := by nlinarith [sq_nonneg (k-1)]
  have hroot := Real.rpow_le_rpow (by linarith : 0 ≤ 1+energy) hi (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (by positivity : 0 ≤ A*s+k^2)] at hroot
  have hsplit := Real.rpow_add_le_add_rpow hA (sq_nonneg k) (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (1/3:ℝ) ≤ 1)
  have heq : (k^2)^(1/3 : ℝ) = k^(-(1/3) : ℝ)*k := by
    rw [← Real.rpow_natCast_mul hkpos.le, ← Real.rpow_add_one hkpos.ne']
    norm_num
  have hcombined := (hK.trans hcubic).trans (mul_le_mul_of_nonneg_left
    (hroot.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))) hC)
  rw [heq] at hcombined
  calc
    mass ≤ C*(5^(1/3 : ℝ)*((A*s)^(1/3 : ℝ) + k^(-(1/3) : ℝ)*k))/(c*k) := by
      apply (le_div_iff₀ (mul_pos hc hkpos)).2
      simpa only [mul_comm mass] using hcombined
    _ = _ := by field_simp

end CliqueSearch
