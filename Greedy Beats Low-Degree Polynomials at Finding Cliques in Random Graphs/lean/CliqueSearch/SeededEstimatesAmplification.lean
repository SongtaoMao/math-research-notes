import CliqueSearch.BlockAmplification
import CliqueSearch.SeededEstimatesBasic

/-! Averaging the linear amplification bound over the independent seed
preserves the success probability and the expected edge influence. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped BigOperators

theorem seeded_block_amplification (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    {b A c : ℝ} (hb : 1/2 < b) (hA : 0 < A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (k : ℝ), 0 < k → ∀ {Ω : Type*} [MeasurableSpace Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Graph n → Ω → Point n),
      (∀ G, Measurable (g G)) → (∀ᵐ x ∂jointLaw n p ν, g x.1 x.2 ∈ cappedHull x.1 m) →
      (∀ G w, ‖g G w‖^2 ≤ A*k) →
      let η := (jointLaw n p ν).real {x | c*k ≤ ((above b (g x.1 x.2)).card : ℝ)}
      η*k^3 ≤ C*(η+∫ w, vectorInfluence p (fun G => g G w) ∂ν) := by
  obtain ⟨C,hC,H⟩ := deterministic_block_amplification p hp h1 hb hA hc
  refine ⟨C,hC,?_⟩
  intro n m k hk Ω ms ν pr g hm hg hnorm
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let D := {x : Graph n × Ω | c*k ≤ ((above b (g x.1 x.2)).card:ℝ)}
  let M (w : Ω) := μ.real {G | c*k ≤ ((above b (g G w)).card:ℝ)}
  have hgmeas : Measurable (fun x : Graph n × Ω => g x.1 x.2) := measurable_from_prod_countable_right hm
  have hmeas : MeasurableSet D := by
    have hset : Measurable (fun x : Graph n × Ω => above b (g x.1 x.2)) := by
      apply measurable_finset_iff.mpr
      intro i
      have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hgmeas
      simpa [above] using measurableSet_setOfPred.mp (measurableSet_le (measurable_const (a:=b)) hcoord)
    have hcard : Measurable (fun u : Finset (Fin n) => (u.card:ℝ)) := .of_discrete
    exact measurableSet_le measurable_const (hcard.comp hset)
  let I := D.indicator (1 : Graph n × Ω → ℝ)
  have hi : Integrable I (μ.prod ν) := (integrable_const (1:ℝ)).indicator hmeas
  have hmass (w : Ω) : (∫ G, I (G,w) ∂μ) = M w := by
    have hs : MeasurableSet ((fun G : Graph n => (G,w)) ⁻¹' D) :=
      hmeas.preimage (measurable_id.prodMk measurable_const)
    exact integral_indicator_one hs
  have hM : Integrable M ν := by
    simpa only [hmass] using hi.integral_prod_right
  have hav : (∫ w, M w ∂ν) = (jointLaw n p ν).real D := by
    simp_rw [← hmass]
    rw [← integral_prod_symm I hi]
    exact integral_indicator_one hmeas
  let v := feasibleSeedScore (m:=m) g
  have hv (G) := measurable_feasibleSeedScore (m:=m) g G (hm G)
  have hvh (G) (w) := feasibleSeedScore_mem (m:=m) g G w
  have hae := feasibleSeedScore_ae ν p hp h1 g hg
  have hI : Integrable (fun w => vectorInfluence p (fun G => g G w)) ν :=
    (integrable_vectorInfluence ν p v hvh hv).congr (hae.mono fun w hw => congrArg (vectorInfluence p) hw)
  have h := integral_mono_ae (hM.mul_const (k^3)) ((hM.add hI).const_mul C)
    ((ae_seed_all_graphs ν p hp h1 (fun G w => g G w ∈ cappedHull G m) hg).mono
      (fun w hw => H n m k hk _ hw (fun G => hnorm G w)))
  simp only [Pi.add_apply,integral_mul_const,integral_const_mul,integral_add hM hI,hav] at h
  exact h

end CliqueSearch
