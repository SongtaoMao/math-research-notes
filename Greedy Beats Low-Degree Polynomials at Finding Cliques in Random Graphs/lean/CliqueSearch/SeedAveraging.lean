import CliqueSearch.Theorem11
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-! Pass from a bound for deterministic polynomial scores to an arbitrary independent
seed. Jensen is applied to the graph energy of each seed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace CliqueSearch

def FixedLowerBound : Prop :=
  ∀ (p : unitInterval), 0 < (p:ℝ) → (p:ℝ) < 1 →
  ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ C : ℝ, 0 < C ∧
  ∀ (n s D : ℕ), 1 ≤ s → s ≤ n → ∀ f : Score n, HasDegree D f →
    (SimpleGraph.binomialRandom (Fin n) p).real {G | success G (f G) s τ} ≤
       C * (((D:ℝ)/(s:ℝ)^3 * (∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p))^(1/3:ℝ)
           + (s:ℝ)^(-(1/3):ℝ))

private theorem integrable_cubeRoot {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : Integrable h ν) (hn : ∀ w, 0 ≤ h w) :
    Integrable (fun w => (h w)^(1/3:ℝ)) ν := by
  have hc : Continuous (fun x : ℝ => x^(1/3:ℝ)) := Real.continuous_rpow_const (by norm_num)
  refine ((integrable_const (1:ℝ)).add hh).mono' (hc.comp_aestronglyMeasurable hh.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hn w) _)]
  change (h w)^(1/3:ℝ) ≤ 1+h w
  rcases le_total (h w) 1 with hw | hw
  · linarith [Real.rpow_le_one (hn w) hw (by norm_num : 0 ≤ (1/3:ℝ)), hn w]
  · linarith [Real.rpow_le_self_of_one_le hw (by norm_num : (1/3:ℝ) ≤ 1)]

theorem lowerBound_of_fixedLowerBound (fixed : FixedLowerBound) : LowerBound := by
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
  have hnu (w) : 0 ≤ u w := mul_nonneg ha (integral_nonneg fun _ => hnF _)
  have hu : Integrable u ν := hiF.integral_prod_right.const_mul a
  have hroot := integrable_cubeRoot ν hu hnu
  have hJ := (Real.concaveOn_rpow (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : (1/3:ℝ)≤1)).le_map_integral
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/3:ℝ))).continuousOn isClosed_Ici
    (ae_of_all ν hnu) hu hroot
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
  have hpoint (w) : (∫ G, oneA (G,w) ∂μ) ≤ C*((u w)^(1/3:ℝ) + (s:ℝ)^(-(1/3):ℝ)) := by
    rw [hmass]
    exact hfix n s D hs hsn (fun G => f G w) (hd w)
  have hle := integral_mono hiA.integral_prod_right ((hroot.add (integrable_const _)).const_mul C) hpoint
  rw [integral_const_mul] at hle
  simp only [Pi.add_apply, integral_add hroot (integrable_const _), integral_const] at hle
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add_left
  refine hJ.trans (Real.rpow_le_rpow (integral_nonneg hnu) ?_ (by norm_num))
  change (∫ w, a*E w ∂ν) ≤ Γ*D/(s:ℝ)^2
  rw [integral_const_mul]
  calc
    _ ≤ a*(Γ*s) := mul_le_mul_of_nonneg_left hbudget ha
    _ = _ := by dsimp [a]; field_simp

end CliqueSearch
