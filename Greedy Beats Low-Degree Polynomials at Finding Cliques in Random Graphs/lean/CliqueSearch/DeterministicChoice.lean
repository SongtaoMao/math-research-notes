import CliqueSearch.BlockLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Fixing the independent choices of retained sets under the original graph law. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped ENNReal BigOperators

theorem deterministic_probability {n s : ℕ} (p : unitInterval) (f : Score n) (τ : ℝ) :
    1 - successProb p (Measure.dirac ()) (deterministic f) s τ =
      (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬success G (f G) s τ} := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  change 1-((μ.prod (Measure.dirac ())).real {x : Graph n × Unit | success x.1 (f x.1) s τ}) = _
  rw [Measure.prod_dirac, Measure.real, Measure.map_apply .of_discrete .of_discrete]
  exact (probReal_compl_eq_one_sub (μ := μ) (s := {G | success G (f G) s τ}) .of_discrete).symm

theorem deterministic_energy {n : ℕ} (p : unitInterval) (f : Score n) :
    meanEnergy p (Measure.dirac ()) (deterministic f) =
      ENNReal.ofReal (∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  change (∫⁻ x : Graph n × Unit, ENNReal.ofReal (energy (f x.1)) ∂μ.prod (Measure.dirac ())) = _
  rw [Measure.prod_dirac, lintegral_map .of_discrete .of_discrete]
  exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall (fun G => Finset.sum_nonneg fun _ _ => sq_nonneg _))).symm

theorem fix_bad_event_and_energy {n : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : unitInterval) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → Score n) (bad : Ω → Set (Graph n)) (δ E : ℝ) (hδ : 0 < δ) (hE : 0 < E)
    (hfail : (jointLaw n p ν).real {x | x.1 ∈ bad x.2} ≤ δ)
    (hcost : (∫ x, energy (f x.2 x.1) ∂jointLaw n p ν) ≤ E) :
    ∃ a, (SimpleGraph.binomialRandom (Fin n) p).real (bad a) ≤ 2*δ ∧
      meanEnergy p (Measure.dirac ()) (deterministic (f a)) ≤ ENNReal.ofReal (2*E) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A := bad
  let F := fun a => μ.real (A a)
  let N := fun a => ∫ G, energy (f a G) ∂μ
  let P := jointLaw n p ν
  have hs : ∑ a : Ω, ν.real {a} = 1 := by simp
  have weighted (v : Ω → ℝ) : ∫ a, v a ∂ν = ∑ a : Ω, ν.real {a}*v a := by
    simpa only [smul_eq_mul] using integral_fintype (μ:=ν) (f:=v) Integrable.of_finite
  have he (a) : 0 ≤ N a := integral_nonneg (fun G => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf : ∑ a : Ω, ν.real {a} * F a ≤ δ := by
    rw [← weighted F]
    let bad := {x : Graph n × Ω | x.1 ∈ A x.2}
    let I := bad.indicator (1 : Graph n × Ω → ℝ)
    have hi (a) : (fun G => I (G,a)) = (A a).indicator (1 : Graph n → ℝ) := by ext G; rfl
    have hprod := integral_prod_symm (μ := μ) (ν := ν) I Integrable.of_finite
    simp_rw [hi, integral_indicator_one (.of_discrete : MeasurableSet (A _))] at hprod
    change (∫ a, μ.real (A a) ∂ν) ≤ δ
    rw [← hprod]
    exact (integral_indicator_one (μ := P) (.of_discrete : MeasurableSet bad)).le.trans hfail
  have hn : ∑ a : Ω, ν.real {a} * N a ≤ E := by
    rw [← weighted N]
    exact (integral_prod_symm (μ := μ) (ν := ν) (fun x => energy (f x.2 x.1)) Integrable.of_finite).symm.le.trans hcost
  obtain ⟨a,h₁,h₂⟩ := fix_two_averages (fun a : Ω => ν.real {a}) F N (fun _ => measureReal_nonneg)
    hs (fun _ => measureReal_nonneg) he hδ hE hf hn
  exact ⟨a, h₁,
    (deterministic_energy p (f a)).le.trans (ENNReal.ofReal_le_ofReal h₂)⟩

theorem fix_retained_scores {n s : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : unitInterval) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → Score n) (τ δ E : ℝ) (hδ : 0 < δ) (hE : 0 < E)
    (hfail : (jointLaw n p ν).real {x | ¬success x.1 (f x.2 x.1) s τ} ≤ δ)
    (hcost : (∫ x, energy (f x.2 x.1) ∂jointLaw n p ν) ≤ E) :
    ∃ a, 1-successProb p (Measure.dirac ()) (deterministic (f a)) s τ ≤ 2*δ ∧
      meanEnergy p (Measure.dirac ()) (deterministic (f a)) ≤ ENNReal.ofReal (2*E) := by
  obtain ⟨a,ha,he⟩ := fix_bad_event_and_energy p ν f
    (fun a => {G | ¬success G (f a G) s τ}) δ E hδ hE hfail hcost
  exact ⟨a,(deterministic_probability p (f a) τ).le.trans ha,he⟩

end CliqueSearch
