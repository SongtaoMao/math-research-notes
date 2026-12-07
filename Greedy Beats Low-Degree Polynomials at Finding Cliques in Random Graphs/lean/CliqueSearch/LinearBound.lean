import CliqueSearch.Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! The linear success bound and its reduction to deterministic scores.
At this stage integration over the independent seed is linear. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
universe u
namespace CliqueSearch

def LinearBound : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
  ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ C : ℝ, 0 < C ∧
  ∀ (n s D : ℕ), 1 ≤ s → s ≤ n → ∀ Γ : ℝ, 0 ≤ Γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : RandomScore n Ω), ScoreMeasurable f → HasSeedDegree D f →
    meanEnergy p ν f ≤ ENNReal.ofReal (Γ * s) →
    successProb p ν f s τ ≤ C * (Γ * D / (s : ℝ)^2 + 1/(s:ℝ))

def FixedLinearBound : Prop :=
  ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
  ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ C : ℝ, 0 < C ∧
  ∀ (n s D : ℕ), 1 ≤ s → s ≤ n → ∀ f : Score n, HasDegree D f →
    (SimpleGraph.binomialRandom (Fin n) p).real {G | success G (f G) s τ} ≤
       C * ((D:ℝ)/(s:ℝ)^3 * (∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p) + 1/(s:ℝ))

theorem linearBound_of_fixedLinearBound (fixed : FixedLinearBound) : LinearBound := by
  intro p hp h1 τ ht ht'
  obtain ⟨C,hC,hfix⟩ := fixed p hp h1 τ ht ht'
  refine ⟨C,hC,?_⟩
  intro n s D hs hsn Γ hΓ Ω _ ν _ f hm hd he
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let F := fun x : Graph n × Ω => energy (f x.1 x.2)
  let E := fun w : Ω => ∫ G, F (G,w) ∂μ
  let A := {x : Graph n × Ω | success x.1 (f x.1 x.2) s τ}
  let oneA := A.indicator fun _ => (1:ℝ)
  have hmA : MeasurableSet A := measurableSet_success hm s τ
  have hiA : Integrable oneA (μ.prod ν) := (integrable_const (1:ℝ)).indicator hmA
  have hmF : Measurable F := Finset.measurable_fun_sum _ (fun i _ => (hm i).pow_const 2)
  have hnF (x) : 0 ≤ F x := energy_nonneg _
  have hfin := lt_of_le_of_lt he ENNReal.ofReal_lt_top
  have hiF : Integrable F (μ.prod ν) :=
    (lintegral_ofReal_ne_top_iff_integrable hmF.aestronglyMeasurable (ae_of_all _ hnF)).mp hfin.ne
  have hbudget : (∫ w, E w ∂ν) ≤ Γ*s := by
    rw [show (∫ w, E w ∂ν) = ∫ x, F x ∂μ.prod ν from (integral_prod_symm _ hiF).symm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnF) hmF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hΓ (Nat.cast_nonneg _)) he
  have hsn' : 0 < (s:ℝ) := by exact_mod_cast hs
  let a := (D:ℝ)/(s:ℝ)^3
  let u := fun w => a*E w
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hu : Integrable u ν := hiF.integral_prod_right.const_mul a
  have hmass (w) : (∫ G, oneA (G,w) ∂μ) = μ.real {G | success G (f G w) s τ} := by
    have hsA : MeasurableSet ((fun G : Graph n => (G,w)) ⁻¹' A) :=
      hmA.preimage (measurable_id.prodMk (measurable_const (a := w)))
    change (∫ G, ((fun G => (G,w)) ⁻¹' A).indicator (fun _ => (1:ℝ)) G ∂μ) = _
    rw [integral_indicator hsA,integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    rfl
  have heq : successProb p ν f s τ = ∫ w, ∫ G, oneA (G,w) ∂μ ∂ν := by
    rw [← integral_prod_symm _ hiA, show (∫ x, oneA x ∂μ.prod ν) = (μ.prod ν).real A by
      simp [oneA, integral_indicator hmA]]
    rfl
  rw [heq]
  have hpoint (w) : (∫ G, oneA (G,w) ∂μ) ≤ C*(u w + 1/(s:ℝ)) := by
    rw [hmass]
    exact hfix n s D hs hsn (fun G => f G w) (hd w)
  have hle := integral_mono hiA.integral_prod_right ((hu.add (integrable_const _)).const_mul C) hpoint
  rw [integral_const_mul] at hle
  simp only [Pi.add_apply, integral_add hu (integrable_const _), integral_const] at hle
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add_left
  change (∫ w, a*E w ∂ν) ≤ Γ*D/(s:ℝ)^2
  rw [integral_const_mul]
  calc
    _ ≤ a*(Γ*s) := mul_le_mul_of_nonneg_left hbudget ha
    _ = _ := by dsimp [a]; field_simp

end CliqueSearch
