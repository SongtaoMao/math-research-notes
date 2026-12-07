import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The randomized weight used to amplify rare outputs. Its squared variation
is integrated over the same uniform variable before and after an edge flip. -/
noncomputable section

namespace CliqueSearch

/-- Write the weight with a division outside the positive part, so it also
has the intended value zero when `a = 0`. -/
def amplificationWeight (a u : ℝ) : ℝ := max 0 (a^2-u) / a^2

theorem amplificationWeight_mem_Icc {a u : ℝ} (hu : 0 ≤ u) :
    amplificationWeight a u ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : a = 0
  · simp [amplificationWeight,h]
  · have hp : 0 < a^2 := sq_pos_of_ne_zero h
    exact ⟨div_nonneg (le_max_left _ _) hp.le,
      (div_le_one hp).mpr (max_le hp.le (by linarith))⟩

theorem amplificationWeight_pos_iff {a u : ℝ} (hu : 0 ≤ u) :
    0 < amplificationWeight a u ↔ u < a^2 := by
  by_cases h : a = 0
  · simp [amplificationWeight,h,not_lt.mpr hu]
  · simp [amplificationWeight, div_pos_iff_of_pos_right (sq_pos_of_ne_zero h)]

theorem amplificationWeight_gt_iff {a u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    t < amplificationWeight a u ↔ u < (1-t)*a^2 := by
  by_cases h : a = 0
  · simp [amplificationWeight,h,not_lt.mpr hu,not_lt.mpr ht]
  · have hp := sq_pos_of_ne_zero h
    rw [amplificationWeight, lt_div_iff₀ hp, lt_max_iff]
    rw [or_iff_right (not_lt.mpr (mul_nonneg ht hp.le))]
    constructor <;> intro hx <;> linarith

theorem amplificationWeight_continuous (a : ℝ) : Continuous (amplificationWeight a) := by
  unfold amplificationWeight
  fun_prop

private theorem integral_weight_tail (L B : ℝ) :
    (∫ u in L..B, ((B-u)/B)^2) = (B-L)^3 / (3*B^2) := by
  calc
    _ = ∫ u in L..B, B⁻¹^2 * (B-u)^2 := by
      apply intervalIntegral.integral_congr; intro x _; ring
    _ = B⁻¹^2 * ∫ u in L..B, (B-u)^2 := intervalIntegral.integral_const_mul _ _
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^2) B, integral_pow]
      simp
      ring

private theorem weightIntegral (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hb' : 0 < b) :
    (∫ u in (0:ℝ)..1, (amplificationWeight a u - amplificationWeight b u)^2) =
      (b^2 - a^2)^2 / (3*b^2) := by
  let A := a^2
  let B := b^2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 < B := sq_pos_of_pos hb'
  have hAB : A ≤ B := pow_le_pow_left₀ ha hab 2
  have hB1 : B ≤ 1 := by dsimp [B]; nlinarith [mul_nonneg hb'.le (sub_nonneg.mpr hb)]
  let d := fun u => (amplificationWeight a u-amplificationWeight b u)^2
  have hd : Continuous d := ((amplificationWeight_continuous a).sub
    (amplificationWeight_continuous b)).pow 2
  have head : (∫ u in (0:ℝ)..A, d u) = (B⁻¹-A⁻¹)^2 * A^3 / 3 := by
    by_cases h : A=0
    · simp [h]
    have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
    calc
      _ = ∫ u in (0:ℝ)..A, (B⁻¹-A⁻¹)^2 * u^2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hA] at hu
        change (max 0 (A-u)/A - max 0 (B-u)/B)^2 = _
        rw [max_eq_right (sub_nonneg.mpr hu.2),max_eq_right (sub_nonneg.mpr (hu.2.trans hAB))]
        field_simp
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring
  have mid : (∫ u in A..B, d u) = (B-A)^3/(3*B^2) := by
    apply Eq.trans _ (integral_weight_tail A B)
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hAB] at hu
    change (max 0 (A-u)/A - max 0 (B-u)/B)^2 = _
    rw [max_eq_left (sub_nonpos.mpr hu.1), max_eq_right (sub_nonneg.mpr hu.2)]
    ring
  have tail : (∫ u in B..1, d u) = 0 := by
    calc
      _ = ∫ _ : ℝ in B..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hB1] at hu
        change (max 0 (A-u)/A - max 0 (B-u)/B)^2 = 0
        simp [max_eq_left (sub_nonpos.mpr (hAB.trans hu.1)),
          max_eq_left (sub_nonpos.mpr hu.1)]
      _ = _ := by simp
  change (∫ u in (0:ℝ)..1, d u) = (B-A)^2 / (3*B)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 B)
    (hd.intervalIntegrable B 1), ← intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable 0 A) (hd.intervalIntegrable A B),head,mid,tail]
  by_cases h : A=0
  · rw [h]; field_simp; ring
  · field_simp; ring

/-- Mean square variation of the randomized coefficient. No pointwise
Lipschitz bound uniform in the seed would suffice here. -/
theorem amplificationWeight_mean_sq_le {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, (amplificationWeight a u - amplificationWeight b u)^2) ≤
      (4/3 : ℝ)*(a-b)^2 := by
  wlog hab : a ≤ b generalizing a b
  · have flip := this hb ha (le_of_not_ge hab)
    convert flip using 1
    · apply intervalIntegral.integral_congr; intro u _; ring
    · ring
  by_cases h : b=0
  · have ha' : a=0 := le_antisymm (hab.trans_eq h) ha.1
    simp [h,ha']
  have hp := lt_of_le_of_ne hb.1 (Ne.symm h)
  rw [weightIntegral a b ha.1 hab hb.2 hp, div_le_iff₀ (by positivity)]
  have hh : (a+b)^2 ≤ 4*b^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith [ha.1] : 0 ≤ a+3*b)]
  calc
    (b^2-a^2)^2 = (a-b)^2*(a+b)^2 := by ring
    _ ≤ (a-b)^2*(4*b^2) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

end CliqueSearch
