import CliqueSearch.AmplificationProbability
import Mathlib.Algebra.Order.Ring.Pow

/-! A constant chance of a useful first block when the number of independent
blocks is at least the reciprocal activation probability. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace CliqueSearch

private theorem inactive_power_le_half {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (B : ℕ)
    (h : 1 ≤ (B : ℝ)*q) : (1-q)^B ≤ 1/2 := by
  have hr : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  have hpos : 0 ≤ (1-q)^B := pow_nonneg hr _
  have base : (1-q)*(1+q) ≤ 1 := by nlinarith [sq_nonneg q]
  have powers := pow_le_pow_left₀ (mul_nonneg hr (by linarith [hq.1])) base B
  rw [mul_pow,one_pow] at powers
  have lower := one_add_mul_le_pow (by linarith [hq.1] : -2 ≤ q) B
  nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ (1+q)^B by linarith) hpos]

/-- For independent blocks the probability of a useful first active block
is (1−t)(1−(1−q)^B), where q is the mean squared detector. -/
theorem firstBlock_probability {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Ω → unitInterval) (B : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let ν := μ.prod (volume : Measure unitInterval)
    let w := fun z : Ω × unitInterval => amplificationWeight (α z.1) z.2
    let q := ∫ x, (α x : ℝ)^2 ∂μ
    (Measure.pi (fun _ : Fin B => ν)).real
      (⋃ j : Fin B, firstAmplifiedBlock {z | ¬0 < w z} {z | t < w z} j) =
      (1-t)*(1-(1-q)^B) := by
  dsimp only
  let ν := μ.prod (volume : Measure unitInterval)
  let w := fun z : Ω × unitInterval => amplificationWeight (α z.1) z.2
  let q := ∫ x, (α x : ℝ)^2 ∂μ
  have hw : Measurable w := by
    have ma : Measurable (fun z : Ω × unitInterval => (α z.1 : ℝ)) :=
      (measurable_of_finite (fun x : Ω => (α x : ℝ))).comp measurable_fst
    dsimp [w,amplificationWeight]
    fun_prop
  have h0 : MeasurableSet {z | 0 < w z} := measurableSet_lt measurable_const hw
  have hbig : MeasurableSet {z | t < w z} := measurableSet_lt measurable_const hw
  have p0 : ν.real {z | ¬0 < w z} = 1-q := by
    rw [show {z | ¬0 < w z} = {z | 0 < w z}ᶜ from rfl,probReal_compl_eq_one_sub h0]
    simp only [ν,w,q,amplificationWeight_activation μ α le_rfl zero_le_one, sub_zero,one_mul]
  have pbig : ν.real {z | t < w z} = (1-t)*q := amplificationWeight_activation μ α ht.1 ht.2
  have disj : Disjoint {z | ¬0 < w z} {z | t < w z} :=
    Set.disjoint_left.mpr fun _ h h' => h (ht.1.trans_lt h')
  change (Measure.pi (fun _ : Fin B => ν)).real _ = (1-t)*(1-(1-q)^B)
  have heq := prob_some_firstAmplifiedBlock B ν (A:={z | ¬0 < w z}) (H:={z | t < w z})
    h0.compl hbig disj
  refine heq.trans ?_
  rw [pbig, p0]
  have geom := geom_sum_mul_neg (1-q) B
  rw [show 1-(1-q)=q by ring] at geom
  linear_combination (1-t)*geom

theorem firstBlock_probability_lower {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Ω → unitInterval) (B : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hB : 1 ≤ (B : ℝ) * ∫ x, (α x : ℝ)^2 ∂μ) :
    let ν := μ.prod (volume : Measure unitInterval)
    let w := fun z : Ω × unitInterval => amplificationWeight (α z.1) z.2
    (1-t)/2 ≤ (Measure.pi (fun _ : Fin B => ν)).real
      (⋃ j : Fin B, firstAmplifiedBlock {z | ¬0 < w z} {z | t < w z} j) := by
  dsimp only
  rw [firstBlock_probability μ α B ht]
  let q := ∫ x, (α x : ℝ)^2 ∂μ
  have hq0 : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hq1 : q ≤ 1 := by
    have H := integral_mono (μ:=μ) (f:=fun x => (α x : ℝ)^2) (g:=fun _ => (1:ℝ))
      Integrable.of_finite (integrable_const _) (fun x => by
        nlinarith [mul_nonneg (α x).2.1 (sub_nonneg.mpr (α x).2.2), (α x).2.2])
    simpa [q] using H
  have bound := inactive_power_le_half ⟨hq0,hq1⟩ B hB
  change (1-t)/2 ≤ (1-t)*(1-(1-q)^B)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr bound)]

end CliqueSearch
