import PlantedColoring.GraphonLaw

/-! Continuous mixtures of the entire finite-host graph law. Joint
measurability of a family of graphons implies measurability of every graph
probability, so no separate assumption about Fourier coefficients is needed. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped BigOperators ENNReal
namespace PlantedColoring.GraphonMixture
open Fourier GraphLaw MeasurableFourCycle
variable {Θ E : Type*} [MeasurableSpace Θ] [Fintype E] [DecidableEq E]

private theorem mass_integrable (τ : Measure Θ) [IsProbabilityMeasure τ]
    (P : Θ → Law E) (hmeas : ∀ b, AEStronglyMeasurable (fun t => (P t).mass b) τ) (b : Cube E) :
    Integrable (fun t => (P t).mass b) τ := by
  apply (integrable_const (1:ℝ)).mono' (hmeas b)
  apply ae_of_all; intro t
  rw [Real.norm_eq_abs,abs_of_nonneg ((P t).nonnegative b),←(P t).total]
  exact Finset.single_le_sum (fun x _ => (P t).nonnegative x) (Finset.mem_univ b)

/-- Draw a parameter from τ once per graph, then draw the whole graph from its
conditional probability law. -/
def mix (τ : Measure Θ) [IsProbabilityMeasure τ] (P : Θ → Law E)
    (hmeas : ∀ b, AEStronglyMeasurable (fun t => (P t).mass b) τ) : Law E where
  mass b := ∫ t, (P t).mass b ∂τ
  nonnegative b := integral_nonneg fun t => (P t).nonnegative b
  total := by
    rw [← integral_finsetSum _ (fun b _ => mass_integrable τ P hmeas b)]
    simp only [Law.total,integral_const]; simp

/-- Any signed graph character commutes with an arbitrary probability mixture. -/
theorem moment_mix (τ : Measure Θ) [IsProbabilityMeasure τ] (P : Θ → Law E)
    (hmeas : ∀ b, AEStronglyMeasurable (fun t => (P t).mass b) τ) (F : Finset E) :
    moment (mix τ P hmeas) F = ∫ t, moment (P t) F ∂τ := by
  unfold mix moment mean
  simp only
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum _ (fun b _ => (mass_integrable τ P hmeas b).mul_const (character F b))]

/-- A uniform lower bound on each conditional four-cycle moment survives
mixing on the full graph space. -/
theorem mix_cycle_lower {n : ℕ} (τ : Measure Θ) [IsProbabilityMeasure τ]
    (P : Θ → Law (Edge (Fin n))) (hmeas : ∀ b, AEStronglyMeasurable (fun t => (P t).mass b) τ)
    {m : ℝ} {F : Finset (Edge (Fin n))} (h : ∀ᵐ t ∂τ, m ≤ moment (P t) F) :
    m ≤ moment (mix τ P hmeas) F := by
  rw [moment_mix]
  have hi : Integrable (fun t => moment (P t) F) τ := by
    apply integrable_finsetSum
    exact fun b _ => (mass_integrable τ P hmeas b).mul_const (character F b)
  have hh := integral_mono_ae (integrable_const m) hi h
  simpa using hh

/-- Component label spaces may vary with the mixture parameter. Since the
host graph space is finite, measurability of its atom probabilities is enough. -/
theorem varying_energy {k n D : ℕ} (hD : 4 ≤ D) (τ : Measure Θ) [IsProbabilityMeasure τ]
    (O : Θ → Type*) [∀ t, MeasurableSpace (O t)] (μ : (t : Θ) → Measure (O t))
    [∀ t, IsProbabilityMeasure (μ t)] (K : (t : Θ) → O t × O t → ℝ)
    (hm : ∀ t, Measurable (K t)) (hb : ∀ t a, |K t a| ≤ 1)
    (hsym : ∀ t x y, K t (x,y)=K t (y,x)) (A : (t : Θ) → Fin k → Set (O t))
    (hA : ∀ t i, MeasurableSet (A t i)) (hd : ∀ t, Pairwise (Function.onFun Disjoint (A t)))
    (hu : ∀ t, ⋃ i, A t i = univ)
    (hin : ∀ t i, ∀ᵐ a ∂((μ t).prod (μ t)).restrict (A t i ×ˢ A t i), K t a = -1)
    (hmeas : ∀ b, AEStronglyMeasurable (fun t => (GraphonLaw.law n (μ t) (K t) (hm t) (hb t)).mass b) τ) :
    3*(n.choose 4:ℝ)/(k:ℝ)^6 ≤ uniform (fun x =>
      (projected (mix τ (fun t => GraphonLaw.law n (μ t) (K t) (hm t) (hb t)) hmeas) D x)^2)-1 := by
  let P := fun t => GraphonLaw.law n (μ t) (K t) (hm t) (hb t)
  have hh := CycleCount.energy_bound hD (mix τ P hmeas) (show 0 ≤ 1/(k:ℝ)^3 by positivity)
    (fun F hF => mix_cycle_lower τ P hmeas (ae_of_all _ fun t => by
      change 1/(k:ℝ)^3 ≤ moment (GraphonLaw.law n (μ t) (K t) (hm t) (hb t)) F
      rw [GraphonLaw.cycle_marginal (μ t) (K t) (hm t) (hb t) (hsym t) hF,sampled_eq_cycle]
      exact measurable_kernel _ _ (hm t) (hb t) (hsym t) (A t) (hA t) (hd t) (hu t) (hin t)))
  convert hh using 1; ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem section_meas {K : Θ → Ω × Ω → ℝ} (hm : Measurable (uncurry K)) (t : Θ) :
    Measurable (K t) := hm.comp (measurable_const.prodMk measurable_id)

/-- Integrating over all vertex labels preserves joint measurability of the
conditional probability of each individual labeled graph. -/
theorem measurable_graph_mass (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Θ → Ω × Ω → ℝ) (hm : Measurable (uncurry K)) (hb : ∀ t a, |K t a| ≤ 1)
    (b : Cube (Edge (Fin n))) :
    Measurable (fun t => (GraphonLaw.law n μ (K t) (section_meas hm t) (hb t)).mass b) := by
  let f (a : Θ × (Fin n → Ω)) := ∏ e : Edge (Fin n),
    weight (K a.1 (a.2 e.val.1,a.2 e.val.2)) (b e)
  have hf : Measurable f := by
    apply Finset.measurable_prod; intro e _
    have he : Measurable (fun a : Θ × (Fin n → Ω) => K a.1 (a.2 e.val.1,a.2 e.val.2)) :=
      hm.comp (measurable_fst.prodMk (((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd)))
    unfold weight; fun_prop
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem signed_meas {W : Θ → Ω × Ω → ℝ} (hm : Measurable (uncurry W)) :
    Measurable (uncurry (fun t => signed (W t))) :=
  (measurable_const.mul hm).sub measurable_const

/-- Probability law of a jointly measurable family of graphons mixed by an
arbitrary probability measure on the parameter space. -/
def graphonMix (n : ℕ) (τ : Measure Θ) [IsProbabilityMeasure τ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Θ → Ω × Ω → ℝ)
    (hm : Measurable (uncurry W)) (hw : ∀ t a, W t a ∈ Icc 0 1) :
    Law (Edge (Fin n)) :=
  mix τ (fun t => GraphonLaw.law n μ (signed (W t)) (section_meas (signed_meas hm) t) (signed_bound (hw t)))
    (fun b => (measurable_graph_mass n μ (fun t => signed (W t)) (signed_meas hm)
      (fun t => signed_bound (hw t)) b).aestronglyMeasurable)

/-- For jointly measurable graphons the energy bound for the whole mixture
requires only their probability-kernel and color-partition assumptions. The
partition may itself depend on the sampled parameter. -/
theorem graphon_energy {k n D : ℕ} (hD : 4 ≤ D) (τ : Measure Θ) [IsProbabilityMeasure τ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Θ → Ω × Ω → ℝ)
    (hm : Measurable (uncurry W)) (hw : ∀ t a, W t a ∈ Icc 0 1)
    (hsym : ∀ t x y, W t (x,y)=W t (y,x))
    (A : Θ → Fin k → Set Ω) (hA : ∀ t i, MeasurableSet (A t i))
    (hd : ∀ t, Pairwise (Function.onFun Disjoint (A t))) (hu : ∀ t, ⋃ i, A t i = univ)
    (hin : ∀ t i, ∀ᵐ a ∂(μ.prod μ).restrict (A t i ×ˢ A t i), W t a=0) :
    3*(n.choose 4:ℝ)/(k:ℝ)^6 ≤ uniform (fun x => (projected (graphonMix n τ μ W hm hw) D x)^2)-1 := by
  unfold graphonMix
  apply varying_energy hD τ (fun _ => Ω) (fun _ => μ) (fun t => signed (W t))
    (section_meas (signed_meas hm)) (fun t => signed_bound (hw t))
    (fun t x y => by simp only [signed,hsym t x y]) A hA hd hu _ _
  intro t i; filter_upwards [hin t i] with a ha; simp [signed,ha]

end PlantedColoring.GraphonMixture
