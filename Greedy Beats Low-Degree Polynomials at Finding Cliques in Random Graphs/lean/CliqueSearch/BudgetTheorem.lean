import CliqueSearch.BudgetFinite
import CliqueSearch.BudgetConstants
import CliqueSearch.UpperParameters
import CliqueSearch.NormBudget

/-! Both parts of the norm-budget theorem, including the choice of degree
uniform in the edge density and in the gap below clique number. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Deterministic scores at every fixed norm factor strictly greater than one. -/
theorem deterministic_budget (Γ : ℝ) (hΓ : 1 < Γ) :
    ∃ C : ℕ, ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 2 → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
      (∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb (1/(p:ℝ)) n) →
      ∀ᶠ n : ℕ in atTop, ∃ f : Score n, HasDegree (C*(s n).choose 2) f ∧
        meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ*s n) ∧
        1-successProb p (Measure.dirac ()) (deterministic f) (s n) 0 ≤ (8*Γ/(Γ-1))/Real.log n := by
  obtain ⟨K,hK,construct⟩ := finite_budget_upper
  obtain ⟨T,d,σ,hT,hd,hσ,hscale⟩ := choose_budget_constants hΓ hK
  refine ⟨max d 5+1,?_⟩
  intro p hp hp' ε he he' s hs hsl
  let L := max 10 (2*d)
  have h10 : 10 ≤ L := Nat.le_max_left .. 
  have hL : 1 ≤ L := by omega
  have hdL : 2*d ≤ L := Nat.le_max_right ..
  have ht : Tendsto (fun n : ℕ => 1/Real.log n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventual_block_parameters_upto L hL hp hp' he he' s hs hsl,
    ht.eventually_lt_const hσ] with n hn hσn
  obtain ⟨B,m,q,hB,hBm,hsn,hsm,hr,hr',hBr,hq,hbud,hsmall⟩ := hn
  have hq0 : 0 ≤ q := by linarith
  have h10' : (10:ℝ) ≤ L := by exact_mod_cast h10
  have hsmall10 : 10*(s n:ℝ)*(s n:ℝ)*q ≤ (m:ℝ)/2 := by
    apply le_trans _ hsmall
    gcongr
  have hnum := retention_admissible p hsn (r:=1/Real.log n) (by linarith) hq hbud hsmall10
  obtain ⟨f,hD,hE,hP⟩ := construct n B m (s n) d L p (1/Real.log n) q T Γ hB hBm hsn hsm
    hr hr' hBr hq0 hbud hsmall hnum h10 hdL hd hT hΓ (hscale _ hr.le hσn.le)
  exact ⟨f,hD,hE,by simpa only [mul_one_div] using hP⟩

/-- At unit norm budget, a single independent coin suffices for any fixed
confidence. The degree constant depends on the prescribed confidence alone. -/
theorem unit_budget (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C : ℕ, ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 2 → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
      (∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb (1/(p:ℝ)) n) →
      ∀ᶠ n : ℕ in atTop, ∃ (a : unitInterval) (f : RandomScore n Bool),
        ScoreMeasurable f ∧ HasSeedDegree (C*(s n).choose 2) f ∧
        meanEnergy p (bernoulliMeasure true false a) f ≤ ENNReal.ofReal (s n) ∧
        1-δ ≤ successProb p (bernoulliMeasure true false a) f (s n) 0 := by
  let Γ := 1+δ/4
  have hΓ : 1 < Γ := by dsimp [Γ]; linarith
  have hΓp : 0 < Γ := by linarith
  obtain ⟨C,hC⟩ := deterministic_budget Γ hΓ
  refine ⟨C,?_⟩
  intro p hp hp' ε he he' s hs hsl
  have ht : Tendsto (fun n : ℕ => (8*Γ/(Γ-1))/Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (8*Γ/(Γ-1))
  filter_upwards [hC p hp hp' ε he he' s hs hsl,hs.eventually_ge_atTop 1,
    ht.eventually_lt_const (show 0 < δ/2 by linarith)] with n hn hs1 herr
  obtain ⟨f,hD,hE,hP⟩ := hn
  obtain ⟨a,g,hm,hd,he,hr⟩ := unit_budget_from_deterministic (τ:=0) hs1 p hΓ.le f hD hE
  refine ⟨a,g,hm,hd,he,?_⟩
  rw [hr]
  apply (le_div_iff₀ hΓp).mpr
  dsimp only [Γ]
  nlinarith only [hP,herr,sq_nonneg δ,hδ.le]

end CliqueSearch
