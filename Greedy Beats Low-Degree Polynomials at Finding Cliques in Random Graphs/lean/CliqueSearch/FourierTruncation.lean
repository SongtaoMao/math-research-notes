import CliqueSearch.FourierTruncationAppendix
import CliqueSearch.FourierTruncationDegreeLimit

/-! The fixed-confidence Fourier truncation proposition. The deterministic
candidate list used in this proof is selected by averaging over all s-sets. -/
namespace CliqueSearch.FourierTruncation
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- For s=c log₂ n+O(1), the deterministic degree-D⋆ scores find exactly
s vertices with zero rounding errors with probability at least 1/4−o(1),
and expected squared norm at most (8/9+o(1))s. -/
theorem fixed_probability (s : ℕ → ℕ) {c : ℝ} (hc : 0 < c) (hc' : c < 2)
    (hsize : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, |(s n:ℝ)-c*Real.logb 2 n| ≤ K) :
    Tendsto (fun n => (cutoffDegree ((s n).choose 2) (s n):ℝ)/(s n:ℝ)^2) atTop (𝓝 (1/4)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ f : Score n,
      HasDegree (cutoffDegree ((s n).choose 2) (s n)) f ∧
      (∫ G, energy (f G) ∂law n) ≤ (8/9+η)*(s n:ℝ) ∧
      1/4-η ≤ (law n).real (exactEvent f (s n)) := by
  obtain ⟨K,hK⟩ := hsize
  let ε := (2-c)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : ε < 2 := by dsimp [ε]; linarith
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hlog.eventually_ge_atTop (((k:ℝ)+K)/c),hK] with n h hK'
    have hz := (div_le_iff₀ hc).mp h
    exact_mod_cast (show (k:ℝ) ≤ (s n:ℝ) by linarith [(abs_le.mp hK').1])
  have hsl : ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb 2 n := by
    filter_upwards [hlog.eventually_ge_atTop (K/ε),hK] with n h hK'
    have hz := (div_le_iff₀ he).mp h
    dsimp only [ε] at hz ⊢
    linarith [(abs_le.mp hK').2]
  refine ⟨degree_limit s hs,?_⟩
  intro η hη
  have hl : Tendsto (fun n : ℕ => (1/Real.log n)^2) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).pow 2
  have hsi : Tendsto (fun n => (s n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hs)
  have hr : Tendsto (fun n : ℕ => (1/Real.log n)^2+16/(s n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hl.add (hsi.const_mul 16)
  filter_upwards [eventual_fixed_scores s hs he he' hsl,hl.eventually_lt_const hη,
    hr.eventually_lt_const hη] with n hn h₁ h₂
  obtain ⟨f,hD,hE,hP⟩ := hn
  exact ⟨f,hD,hE.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
    (by linarith only [h₂,hP])⟩

end
end CliqueSearch.FourierTruncation
