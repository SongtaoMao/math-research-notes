import CliqueSearch.MainResult
import CliqueSearch.SearchThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! General fixed-density, logarithmic-target graph corollary. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory Filter
open scoped Topology
universe u

def graphLogTarget (p : unitInterval) (c : ℝ) (n : ℕ) : ℕ := ⌈c*Real.logb (1/(p:ℝ)) n⌉₊

private theorem graphLogTarget_estimates (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    let s := graphLogTarget p c
    let L := Real.log (1/(p:ℝ))
    Tendsto s atTop atTop ∧ ∀ᶠ n : ℕ in atTop, s n ≤ n ∧ 0 < Real.log n ∧
      c/L*Real.log n ≤ (s n:ℝ) ∧ (s n:ℝ) ≤ (2/L)*Real.log n ∧
      (s n:ℝ) ≤ (2-(2-c)/2)*Real.logb (1/(p:ℝ)) n := by
  let L := Real.log (1/(p:ℝ))
  have hb : 1 < 1/(p:ℝ) := (one_lt_div hp).mpr hp'
  have hL : 0 < L := Real.log_pos hb
  let s := graphLogTarget p c
  have ht := (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have large : Tendsto (fun n : ℕ => c*Real.logb (1/(p:ℝ)) n) atTop atTop := ht.const_mul_atTop hc
  constructor
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [large.eventually_ge_atTop (m:ℝ)] with n hn
    exact_mod_cast (hn.trans (Nat.le_ceil _))
  · have loglim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have small := Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [ht.eventually_ge_atTop (2/(2-c)),loglim.eventually_gt_atTop 0,
        small.bound (show 0 < L/2 by positivity)] with n hn hx hsmall
    change 0 < Real.log n at hx
    change 2/(2-c) ≤ Real.logb (1/(p:ℝ)) n at hn
    have lb : 0 ≤ Real.logb (1/(p:ℝ)) n := (by positivity : 0 ≤ 2/(2-c)).trans hn
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc.le lb)
    have slack := (div_le_iff₀ (sub_pos.mpr hc')).mp hn
    have hu : (s n:ℝ) ≤ (2-(2-c)/2)*Real.logb (1/(p:ℝ)) n := by
      change ((⌈c*Real.logb (1/(p:ℝ)) n⌉₊:ℕ):ℝ) ≤ _
      linarith
    have U : (s n:ℝ) ≤ 2/L*Real.log n := by
      apply hu.trans
      change (2-(2-c)/2)*(Real.log n/L) ≤ _
      have := mul_nonneg (sub_nonneg.mpr hc'.le) (div_nonneg hx.le hL.le)
      linarith only [this,show 2*(Real.log n/L) = 2/L*Real.log n by ring]
    change ‖Real.log n‖ ≤ L/2*‖(n:ℝ)‖ at hsmall
    rw [Real.norm_of_nonneg hx.le,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsmall
    have ltN : (s n:ℝ) ≤ n := U.trans (by
      rw [div_mul_eq_mul_div,div_le_iff₀ hL]
      linarith)
    have lo := Nat.le_ceil (c*Real.logb (1/(p:ℝ)) n)
    refine ⟨by exact_mod_cast ltN,hx,?_,U,hu⟩
    dsimp only [Real.logb] at lo
    change c/Real.log (1/(p:ℝ))*Real.log n ≤ (⌈c*(Real.log n/Real.log (1/(p:ℝ)))⌉₊:ℕ)
    calc _ = c*(Real.log n/Real.log (1/(p:ℝ))) := by ring
         _ ≤ _ := lo

theorem graph_log_degree_lower (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {c τ Γ : ℝ} (hc : 0 < c) (hc' : c < 2) (hτ : 0 ≤ τ) (hτ' : τ < 1) (hΓ : 0 ≤ Γ)
    (D : ℕ → ℕ) (hD : Tendsto (fun n => (D n:ℝ)/(Real.log n)^2) atTop (𝓝 0))
    (Ω : ℕ → Type u) [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)] (f : ∀ n,RandomScore n (Ω n))
    (hm : ∀ᶠ n in atTop, ScoreMeasurable (f n)) (hd : ∀ᶠ n in atTop,HasSeedDegree (D n) (f n))
    (he : ∀ᶠ n in atTop,meanEnergy p (ν n) (f n) ≤ ENNReal.ofReal (Γ*graphLogTarget p c n)) :
    Tendsto (fun n => successProb p (ν n) (f n) (graphLogTarget p c n) τ) atTop (𝓝 0) := by
  obtain ⟨hs,ev⟩ := graphLogTarget_estimates p hp hp' hc hc'
  let a := c/Real.log (1/(p:ℝ))
  have ha : 0 < a := div_pos hc (Real.log_pos ((one_lt_div hp).mpr hp'))
  apply vanishing_success_of_subquadratic_degree paper_lower_bound p hp hp' hτ hτ' hΓ _ D hs
    (ev.mono fun _ h => h.1) _ Ω ν f hm hd he
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (g:=fun n => ((D n:ℝ)/(Real.log n)^2)/a^2) _ (by simpa using hD.div_const (a^2))
  filter_upwards [ev] with n hn
  have h := pow_le_pow_left₀ (mul_nonneg ha.le hn.2.1.le) hn.2.2.1 2
  rw [div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (sq_pos_of_pos hn.2.1) (sq_pos_of_pos ha))
    (by rw [mul_pow,mul_comm] at h; exact h)

theorem graph_log_degree_upper :
    ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ)<1 →
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (f : Score n) (D : ℕ), HasDegree D f ∧ (D:ℝ) ≤ C*(Real.log n)^2 ∧
        meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ₀*graphLogTarget p c n) ∧
        1-successProb p (Measure.dirac ()) (deterministic f) (graphLogTarget p c n) 0 ≤ B/Real.log n := by
  obtain ⟨Γ₀,hΓ,upper⟩ := paper_upper_bound
  refine ⟨Γ₀,hΓ,?_⟩
  intro p hp hp' c hc hc'
  obtain ⟨hs,ev⟩ := graphLogTarget_estimates p hp hp' hc hc'
  obtain ⟨B,hB,construction⟩ := upper p hp hp' ((2-c)/2) (by linarith) (by linarith) _ hs
    (ev.mono fun _ h => h.2.2.2.2)
  let A := 2/Real.log (1/(p:ℝ))
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos ((one_lt_div hp).mpr hp'))
  refine ⟨6*A^2,B,by positivity,hB,?_⟩
  filter_upwards [construction,ev] with n h hn
  obtain ⟨f,hD,he,hP⟩ := h
  let s := graphLogTarget p c n
  refine ⟨f,6*s.choose 2,hD,?_,he,hP⟩
  have hc₂ : ((s.choose 2:ℕ):ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow s 2
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg s) hn.2.2.2.1 2
  rw [mul_pow] at hsq
  push_cast
  nlinarith only [hc₂.trans hsq]

end CliqueSearch
