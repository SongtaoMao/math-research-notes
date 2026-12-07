import CliqueSearch.AmplificationMass
import CliqueSearch.AmplifiedCubic

/-! Choosing the detector and the number of copies for a prescribed rare event. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory

theorem detector_second_moment {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (g : Ω → Point n) {b β m : ℝ} (hβ : 0 ≤ β) (hb : β < b) (hm : 0 < m) :
    μ.real {G | 2*m ≤ ((above b (g G)).card : ℝ)} ≤
      ∫ G, (blockDetector β m ((b-β)*Real.sqrt m) (g G))^2 ∂μ := by
  classical
  let E := {G | 2*m ≤ ((above b (g G)).card : ℝ)}
  have hpoint (G : Ω) : E.indicator (fun _ => (1:ℝ)) G ≤
      (blockDetector β m ((b-β)*Real.sqrt m) (g G))^2 := by
    by_cases h : G ∈ E
    · rw [Set.indicator_of_mem h,blockDetector_eq_one hβ hb hm _ h]; norm_num
    · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
  have h := integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite hpoint
  simpa [E, integral_indicator (MeasurableSet.of_discrete (s := E))] using h

theorem amplification_constants {A b β c k : ℝ} (hA : 0 < A)
    (hc : 0 < c) (hk : 0 < k) :
    2+8*(2*Real.sqrt (A*k))^2/(3*((b-β)*Real.sqrt (c*k/2))^2) =
      2 + 64*A/(3*(b-β)^2*c) := by
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hA.le hk.le),Real.sq_sqrt (by positivity)]
  field_simp
  ring

end CliqueSearch
