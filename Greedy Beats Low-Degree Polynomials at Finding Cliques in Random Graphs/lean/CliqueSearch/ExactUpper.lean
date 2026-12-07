import CliqueSearch.UpperBound
/-! With the slack written in terms of the clique monomial, the polynomial
selects a clique of exactly the requested size with no positive scores outside. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory Filter
open scoped Topology ENNReal

private theorem target_of_monomial_slack {p δ : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hd : 0 < δ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsl : ∀ᶠ n : ℕ in atTop, p^(-((s n).choose 2 : ℝ)/(s n:ℝ)) ≤ (n:ℝ)^(1-δ)) :
    ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-δ)*Real.logb (1/p) n := by
  have hpLog := Real.log_neg hp h1
  have Llarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((-Real.log p)/δ)
  filter_upwards [hsl,hs.eventually_ge_atTop 1,eventually_ge_atTop 1,Llarge] with n sl hs₁ hn hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' : 0 < (s n:ℝ) := by exact_mod_cast hs₁
  have hchoose : ((s n).choose 2:ℝ)*2 = (s n:ℝ)*((s n:ℝ)-1) := by
    have h : (s n).choose 2*2 = s n*(s n-1) := by simpa using Nat.choose_succ_right_eq (s n) 1
    have H := congrArg (fun t : ℕ => (t:ℝ)) h
    simpa [Nat.cast_sub hs₁] using H
  have hquot : -((s n).choose 2:ℝ)/(s n:ℝ) = -((s n:ℝ)-1)/2 := by
    field_simp
    nlinarith
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp _) sl
  rw [Real.log_rpow hp,Real.log_rpow hn',hquot] at hlog
  have hh := (div_le_iff₀ hd).mp hl
  change -Real.log p ≤ Real.log (n:ℝ)*δ at hh
  rw [Real.logb,one_div,Real.log_inv,← mul_div_assoc]
  apply (le_div_iff₀ (neg_pos.mpr hpLog)).mpr
  nlinarith

theorem clique_scores_with_monomial_slack :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    (∀ᶠ n : ℕ in atTop, (p:ℝ)^(-((s n).choose 2:ℝ)/(s n:ℝ)) ≤ (n:ℝ)^(1-δ)) →
    ∀ᶠ n : ℕ in atTop, ∃ f : Score n, HasDegree (6*(s n).choose 2) f ∧
      meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ*s n) ∧
      (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬exactCliqueScores G (f G) (s n)} ≤
        8/Real.log n := by
  obtain ⟨Γ,hΓ,construct⟩ := finite_upper_bound_exact
  refine ⟨Γ,hΓ,?_⟩
  intro p hp h1 δ hd hd' s hs slack
  have htar := target_of_monomial_slack hp h1 hd s hs slack
  filter_upwards [eventual_block_parameters hp h1 hd (by linarith) s hs htar] with n h
  obtain ⟨B,m,q,hB,hBm,hsn,hsm,hr,hr',hBr,hq,hmom,hsize⟩ := h
  have hnum := retention_admissible p hsn (r:=1/Real.log n) (by linarith) hq hmom hsize
  obtain ⟨f,hD,he,hpr⟩ := construct n B m (s n) p (1/Real.log n) q hB hBm hsn hsm
    hr hr' hBr (zero_le_one.trans hq) hmom hsize hnum
  exact ⟨f,hD,he,by simpa only [mul_one_div] using hpr⟩

end CliqueSearch
