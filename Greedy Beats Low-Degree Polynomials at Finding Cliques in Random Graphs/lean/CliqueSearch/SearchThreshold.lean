import CliqueSearch.Theorem11
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Asymptotic consequence of the cube-root bound for arbitrary growing target sizes. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory Filter
open scoped Topology ENNReal
universe u

theorem vanishing_success_of_subquadratic_degree (bound : LowerBound.{u})
    (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1)
    {τ Γ : ℝ} (ht : 0 ≤ τ) (ht' : τ < 1) (hΓ : 0 ≤ Γ)
    (s D : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hsn : ∀ᶠ n in atTop, s n ≤ n)
    (hsmall : Tendsto (fun n => (D n : ℝ)/(s n : ℝ)^2) atTop (𝓝 0))
    (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (f : ∀ n, RandomScore n (Ω n)) (hm : ∀ᶠ n in atTop, ScoreMeasurable (f n))
    (hd : ∀ᶠ n in atTop, HasSeedDegree (D n) (f n))
    (he : ∀ᶠ n in atTop, meanEnergy p (ν n) (f n) ≤ ENNReal.ofReal (Γ*s n)) :
    Tendsto (fun n => successProb p (ν n) (f n) (s n) τ) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := bound p hp h1 τ ht ht'
  have hroot : Tendsto (fun n => (Γ*((D n:ℝ)/(s n:ℝ)^2))^(1/3:ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1/3) (Or.inr (by norm_num))).tendsto).comp
      (show Tendsto (fun n => Γ*((D n:ℝ)/(s n:ℝ)^2)) atTop (𝓝 0) by
        simpa using hsmall.const_mul Γ)
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using h
  have herr : Tendsto (fun n => (s n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3:ℝ))).comp (tendsto_natCast_atTop_atTop.comp hs)
  apply squeeze_zero' (Eventually.of_forall fun n => (show 0 ≤ successProb p (ν n) (f n) (s n) τ from measureReal_nonneg))
    (g := fun n => C*((Γ*((D n:ℝ)/(s n:ℝ)^2))^(1/3:ℝ)+(s n:ℝ)^(-(1/3):ℝ)))
  · filter_upwards [hs.eventually_ge_atTop 1, hsn, hm, hd, he] with n hn hn' hm' hd' he'
    simpa [mul_div_assoc] using hb n (s n) (D n) hn hn' Γ hΓ (Ω n) (ν n) (f n) hm' hd' he'
  · simpa using (hroot.add herr).const_mul C

end CliqueSearch
