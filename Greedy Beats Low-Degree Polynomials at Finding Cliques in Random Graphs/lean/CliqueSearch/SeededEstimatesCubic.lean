import CliqueSearch.SeededEstimatesBasic

/-! Random-seed posterior and cubic bounds in terms of nonincident influences. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped BigOperators

/-- Conditional row mean, obtained by freezing the incident edges and drawing
all other edges independently at density p. The argument g is the score at the
observed value of the seed. -/
def rowMean {n : ℕ} (p : unitInterval) (g : Graph n → Point n) (G : Graph n) (i : Fin n) :=
  BiasedCube.revealed p (incidentEdges i) (fun y => g (graphOfBits y) i) (graphBits G)

theorem integral_above_rowMean {n : ℕ} (p : unitInterval) (a : ℝ) (g : Graph n → Point n) :
    (∫ G, ((above a (rowMean p g G)).card:ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∑ i, posteriorMass p a g i := by
  rw [integral_eq_cube_mean]
  have per (G : Graph n) : ((above a (rowMean p g G)).card : ℝ) =
      ∑ i : Fin n, if a ≤ rowMean p g G i then (1:ℝ) else 0 := by simp [above,Finset.sum_boole]
  simp_rw [per,BiasedCube.expect_finsum]
  apply Finset.sum_congr rfl
  intro i _
  have hbits (x : Edge n → Bool) : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv x
  unfold posteriorMass
  apply congrArg (BiasedCube.mean (p:ℝ))
  funext x
  simp [rowMean,hbits,BiasedCube.event,posteriorEvent,BiasedCube.bit]

theorem seeded_cubic (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (b : ℝ) (hb : 1/2 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (g : Graph n → Ω → Point n),
      (∀ G, Measurable (g G)) → (∀ᵐ x ∂jointLaw n p ν, g x.1 x.2 ∈ cappedHull x.1 m) →
      (∫ w, ∫ G, ((above b (g G w)).card:ℝ) ∂SimpleGraph.binomialRandom (Fin n) p ∂ν) ≤
        K*(1+∫ w, ∑ i, offCharge p (fun G => g G w) i ∂ν)^(1/3:ℝ) := by
  obtain ⟨K,hK,H⟩ := fixed_seed_cubic p hp h1 b hb
  refine ⟨K,hK,?_⟩
  intro n m Ω ms ν pr g hm hg
  let v := feasibleSeedScore (m:=m) g
  have hv (G) := measurable_feasibleSeedScore (m:=m) g G (hm G)
  have hvh (G) (w) := feasibleSeedScore_mem (m:=m) g G w
  have hae := feasibleSeedScore_ae ν p hp h1 g hg
  have frozen (F : (Graph n → Point n) → ℝ) :
      (∫ w, F (fun G => v G w) ∂ν) = ∫ w, F (fun G => g G w) ∂ν :=
    integral_congr_ae (hae.mono fun w hw => congrArg F hw)
  simp_rw [integral_above_eq_mass]
  rw [← frozen (fun u => ∑ i, scoreMass p b u i),← frozen (fun u => ∑ i, offCharge p u i)]
  exact average_cubic_bound ν hK.le (integrable_seed_scoreMass ν p b v hv)
    (integrable_seed_offInfluence ν p v hvh hv)
    (fun w => Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 _ i)
    (fun w => H n m _ (fun G => hvh G w))

theorem seeded_posterior (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (a : ℝ) (ha : 1/2 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (g : Graph n → Ω → Point n),
      (∀ G, Measurable (g G)) → (∀ᵐ x ∂jointLaw n p ν, g x.1 x.2 ∈ cappedHull x.1 m) →
      (∫ w, ∫ G, ((above a (rowMean p (fun H => g H w) G)).card:ℝ) ∂SimpleGraph.binomialRandom (Fin n) p ∂ν) ≤
        K*(1+(∫ w, ∑ i, offCharge p (fun G => g G w) i ∂ν)^(1/3:ℝ)) := by
  obtain ⟨K,hK,H⟩ := fixed_seed_posterior p hp h1 a ha
  refine ⟨K,hK,?_⟩
  intro n m Ω ms ν pr g hm hg
  let v := feasibleSeedScore (m:=m) g
  have hv (G) := measurable_feasibleSeedScore (m:=m) g G (hm G)
  have hvh (G) (w) := feasibleSeedScore_mem (m:=m) g G w
  have hae := feasibleSeedScore_ae ν p hp h1 g hg
  have frozen (F : (Graph n → Point n) → ℝ) :
      (∫ w, F (fun G => v G w) ∂ν) = ∫ w, F (fun G => g G w) ∂ν :=
    integral_congr_ae (hae.mono fun w hw => congrArg F hw)
  simp_rw [integral_above_rowMean]
  rw [← frozen (fun u => ∑ i, posteriorMass p a u i),← frozen (fun u => ∑ i, offCharge p u i)]
  let J := fun w => ∑ i, offCharge p (fun G => v G w) i
  have hJ := integrable_seed_offInfluence ν p v hvh hv
  have hn (w) : 0 ≤ J w := Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 _ i
  have hc := Real.continuous_rpow_const (by norm_num : 0 ≤ (1/3:ℝ))
  have hr : Integrable (fun w => (J w)^(1/3:ℝ)) ν := by
    apply ((integrable_const (1:ℝ)).add hJ).mono' (hc.comp_aestronglyMeasurable hJ.aestronglyMeasurable)
    filter_upwards with w
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn w) _)]
    change (J w)^(1/3:ℝ) ≤ 1+J w
    rcases le_total (J w) 1 with hw|hw
    · linarith [Real.rpow_le_one (hn w) hw (by norm_num : 0 ≤ (1/3:ℝ)),hn w]
    · linarith [Real.rpow_le_self_of_one_le hw (by norm_num : (1/3:ℝ) ≤ 1)]
  have hj := (Real.concaveOn_rpow (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : (1/3:ℝ) ≤ 1)).le_map_integral
    hc.continuousOn isClosed_Ici (ae_of_all ν hn) hJ hr
  have hi := integral_mono (integrable_seed_posteriorMass ν p a v hv)
    (((integrable_const (1:ℝ)).add hr).const_mul K) (fun w => H n m _ (fun G => hvh G w))
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const (1:ℝ)) hr,integral_const,
    probReal_univ,one_smul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add_right hj 1) hK.le)

end CliqueSearch
