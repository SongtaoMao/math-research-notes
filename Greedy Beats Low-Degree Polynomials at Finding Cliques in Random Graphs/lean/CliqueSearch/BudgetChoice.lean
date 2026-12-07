import CliqueSearch.DeterministicChoice
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped ENNReal

/-- Pay for failure at a tunable price. Choosing a seed at or below the
mean of this combined cost leaves the desired slack in the energy estimate. -/
theorem fix_budget_scores {n s : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : unitInterval) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → Score n) {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 1 < Γ) (hs : 0 < s)
    (hfail : (jointLaw n p ν).real {x | ¬success x.1 (f x.2 x.1) s 0} ≤ δ)
    (hcost : (∫ x, energy (f x.2 x.1) ∂jointLaw n p ν) ≤ ((1+Γ)/2)*s) :
    ∃ a, 1-successProb p (Measure.dirac ()) (deterministic (f a)) s 0 ≤
      (2*Γ/(Γ-1))*δ ∧
      meanEnergy p (Measure.dirac ()) (deterministic (f a)) ≤ ENNReal.ofReal (Γ*s) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A (a : Ω) := {G : Graph n | ¬success G (f a G) s 0}
  let F (a : Ω) := μ.real (A a)
  let N (a : Ω) := ∫ G, energy (f a G) ∂μ
  have hn (a) : 0 ≤ N a := integral_nonneg fun G => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf (a) : 0 ≤ F a := measureReal_nonneg
  have hfavg : ∫ a, F a ∂ν ≤ δ := by
    let bad := {x : Graph n × Ω | x.1 ∈ A x.2}
    let I := bad.indicator (1 : Graph n × Ω → ℝ)
    have hi (a) : (fun G => I (G,a)) = (A a).indicator (1 : Graph n → ℝ) := by ext G; rfl
    have hprod := integral_prod_symm (μ := μ) (ν := ν) I Integrable.of_finite
    simp_rw [hi, integral_indicator_one (.of_discrete : MeasurableSet (A _))] at hprod
    change ∫ a, μ.real (A a) ∂ν ≤ δ
    rw [← hprod]
    exact (integral_indicator_one (μ:=jointLaw n p ν) (.of_discrete : MeasurableSet bad)).le.trans hfail
  have hnavg : ∫ a, N a ∂ν ≤ ((1+Γ)/2)*s :=
    (integral_prod_symm (μ:=μ) (ν:=ν) (fun x => energy (f x.2 x.1)) Integrable.of_finite).symm.le.trans hcost
  let k := ((Γ-1)*s)/(2*δ)
  have hsr : 0 < (s:ℝ) := by exact_mod_cast hs
  have hΓp : 0 < Γ-1 := sub_pos.mpr hΓ
  have hk : 0 < k := by dsimp [k]; positivity
  have hprice : k*δ = ((Γ-1)*s)/2 := by dsimp [k]; field_simp
  obtain ⟨a,ha⟩ := exists_le_integral (μ:=ν) (f:=fun a => N a + k * F a) Integrable.of_finite
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul] at ha
  have ha' : N a + k*F a ≤ Γ*s := by
    linarith only [ha,hnavg,mul_le_mul_of_nonneg_left hfavg hk.le,hprice]
  refine ⟨a,?_,?_⟩
  · rw [deterministic_probability]
    change F a ≤ _
    apply le_of_mul_le_mul_left (a:=k) _ hk
    have h : k*((2*Γ/(Γ-1))*δ) = Γ*s := by dsimp [k]; field_simp
    rw [h]
    linarith [hn a]
  · rw [deterministic_energy]
    exact ENNReal.ofReal_le_ofReal (show N a ≤ Γ*s by linarith [mul_nonneg hk.le (hf a)])

end CliqueSearch
