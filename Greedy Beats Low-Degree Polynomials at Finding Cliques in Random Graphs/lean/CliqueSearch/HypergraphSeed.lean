import CliqueSearch.HypergraphUniformBound
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-! Jensen's inequality for the norm budget, allowing arbitrary independent
random seeds. All moments in the bound depend on the joint score energy. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube
open scoped BigOperators

private theorem root_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {X : Ω → ℝ} (hi : Integrable X ν) (hx : ∀ w, 0 ≤ X w)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Integrable (fun w => (X w)^b) ν := by
  have hc : Continuous (fun x : ℝ => x^b) := Real.continuous_rpow_const hb
  refine ((integrable_const (1:ℝ)).add hi).mono'
    (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hx w) _)]
  change (X w)^b ≤ 1+X w
  rcases le_total (X w) 1 with h | h
  · linarith [Real.rpow_le_one (hx w) h hb,hx w]
  · linarith [Real.rpow_le_self_of_one_le h hb']

private theorem jensen_root {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {X : Ω → ℝ} (hi : Integrable X ν) (hx : ∀ w, 0 ≤ X w)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ w, (X w)^b ∂ν) ≤ (∫ w, X w ∂ν)^b :=
  (Real.concaveOn_rpow hb hb').le_map_integral
    (Real.continuous_rpow_const hb).continuousOn isClosed_Ici (ae_of_all ν hx)
    hi (root_integrable ν hi hx hb hb')

/-- Average the pointwise lower estimate over a general seed space, with only
a bound on its average energy. -/
theorem average_norm_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (W u : Ω → ℝ) (hW : ∀ w, 0 ≤ W w) (hI : Integrable W ν)
    (hU : Integrable u ν) (D B K b c : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) (hB : (∫ w, W w ∂ν) ≤ B)
    (h : ∀ w, u w ≤ K*(1+Real.log (2+W w)^b+(D*W w)^c)) :
    (∫ w, u w ∂ν) ≤ K*(1+Real.log (2+B)^b+(D*B)^c) := by
  let X := fun w => 2+W w
  let L := fun w => Real.log (X w)
  let E := ∫ w, W w ∂ν
  have hE : 0 ≤ E := integral_nonneg hW
  have hX (w) : 0 < X w := by dsimp [X]; linarith [hW w]
  have hL (w) : 0 ≤ L w := Real.log_nonneg (by dsimp [X]; linarith [hW w])
  have hiX : Integrable X ν := (integrable_const (2:ℝ)).add hI
  have hiL : Integrable L ν := by
    refine hiX.mono' ((Real.measurable_log.comp_aemeasurable hiX.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (hL w)]
    exact Real.log_le_self (hX w).le
  have hmean : (∫ w, X w ∂ν) = 2+E := by
    dsimp only [X,E]
    rw [integral_add (integrable_const _) hI,integral_const,smul_eq_mul]
    simp
  have hM : 0 < 2+E := by linarith
  have ht (w) : L w ≤ Real.log (2+E)+(X w/(2+E)-1) := by
    have := Real.log_le_sub_one_of_pos (div_pos (hX w) hM)
    rw [Real.log_div (hX w).ne' hM.ne'] at this
    dsimp [L]
    linarith
  have hlog : (∫ w,L w ∂ν) ≤ Real.log (2+E) := by
    have hi := integral_mono hiL ((integrable_const _).add ((hiX.div_const _).sub (integrable_const _))) ht
    simp only [Pi.add_apply,Pi.sub_apply] at hi
    have his : Integrable (fun w => X w/(2+E)-1) ν := (hiX.div_const _).sub (integrable_const _)
    rw [integral_add (integrable_const _) his,
      integral_sub (hiX.div_const _) (integrable_const _),integral_div,hmean,div_self hM.ne'] at hi
    simpa using hi
  have hLJ := (jensen_root ν hiL hL hb hb').trans (Real.rpow_le_rpow (integral_nonneg hL)
    (hlog.trans (Real.log_le_log hM (show 2+E ≤ 2+B from add_le_add_right hB 2))) hb)
  have hn (w) : 0 ≤ D*W w := mul_nonneg hD (hW w)
  have hDJ := jensen_root ν (hI.const_mul D) hn hc hc'
  rw [integral_const_mul] at hDJ
  have hDJ' := hDJ.trans (Real.rpow_le_rpow (mul_nonneg hD hE)
    (mul_le_mul_of_nonneg_left hB hD) hc)
  have iL := root_integrable ν hiL hL hb hb'
  have iD := root_integrable ν (hI.const_mul D) hn hc hc'
  have hh := integral_mono hU ((((integrable_const (1:ℝ)).add iL).add iD).const_mul K) h
  simp only [Pi.add_apply] at hh
  have hi₁ : Integrable (fun w => 1+L w^b) ν := (integrable_const _).add iL
  rw [integral_const_mul,integral_add hi₁ iD,integral_add (integrable_const _) iL] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  change (∫ w,u w ∂ν) ≤ K*(1+Real.log (2+B)^b+(D*B)^c)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hLJ 1) hDJ') hK)


/-- Joint probability under independent input and seed laws from a pointwise
bound, expressed using the joint (nonnegative) energy integral. -/
theorem average_joint_search {G Ω : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace Ω] (μ : Measure G) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Set (G × Ω)) (hA : MeasurableSet A)
    (F : G × Ω → ℝ) (hF : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (s : ℕ) (D B K b c : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hbudget : (∫⁻ x, ENNReal.ofReal (F x) ∂μ.prod ν) ≤ ENNReal.ofReal B)
    (h : ∀ w, let W := ∫ g,F (g,w) ∂μ
      (s:ℝ)*μ.real {g | (g,w) ∈ A} ≤ K*(1+Real.log (2+W)^b+(D*W)^c)) :
    (s:ℝ)*(μ.prod ν).real A ≤ K*(1+Real.log (2+B)^b+(D*B)^c) := by
  classical
  let W := fun w => ∫ g,F (g,w) ∂μ
  let Z := A.indicator fun _ => (s:ℝ)
  let u := fun w => ∫ g,Z (g,w) ∂μ
  have hfin := lt_of_le_of_lt hbudget ENNReal.ofReal_lt_top
  have hiF := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable
    (ae_of_all (μ.prod ν) hn)).mp hfin.ne
  have hiW : Integrable W ν := hiF.integral_prod_right
  have hiZ : Integrable Z (μ.prod ν) := (integrable_const _).indicator hA
  have hiu : Integrable u ν := hiZ.integral_prod_right
  have hmean : (∫ w,W w ∂ν) ≤ B := by
    rw [show (∫ w,W w ∂ν) = ∫ x,F x ∂μ.prod ν from (integral_prod_symm _ hiF).symm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hbudget
  have hz (w) : u w = (s:ℝ)*μ.real {g | (g,w) ∈ A} := by
    change (∫ g, ((fun g => (g,w)) ⁻¹' A).indicator (fun _ => (s:ℝ)) g ∂μ) = _
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_comm]
    rfl
  have hu := average_norm_bound ν W u (fun w => integral_nonneg (fun g => hn (g,w)))
    hiW hiu D B K b c hD hK hb hb' hc hc' hmean (fun w => (hz w).le.trans (h w))
  have he : (∫ w,u w ∂ν) = (s:ℝ)*(μ.prod ν).real A := by
    change (∫ w, ∫ g,Z (g,w) ∂μ ∂ν) = _
    rw [← integral_prod_symm _ hiZ,show (∫ x,Z x ∂μ.prod ν) = (μ.prod ν).real A*(s:ℝ)
      from integral_indicator_const _ hA,mul_comm]
  rwa [he] at hu

/-- Quantitative lower bound under the joint input/seed law for ordinary
uniform hypergraphs. Each seed may define its own degree-D polynomials. -/
theorem uniform_randomized_degree_bound (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V Ω : Type} [Fintype V] [MeasurableSpace Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν] (s D : ℕ) (Γ : ℝ) (_hΓ : 0 ≤ Γ)
      (P : Ω → V → MvPolynomial (UniformEdge V r) ℝ) (_hd : ∀ w i, (P w i).totalDegree ≤ D),
      let μ := edgeLaw (UniformEdge V r) p
      let f := fun w i (g : UniformEdge V r → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P w i)
      (∀ i, Measurable fun x : (UniformEdge V r → Bool) × Ω => f x.2 i x.1) →
      (∫⁻ x, ENNReal.ofReal (∑ i, f x.2 i x.1 ^ 2) ∂μ.prod ν) ≤ ENNReal.ofReal (Γ*s) →
      (s:ℝ)*(μ.prod ν).real {x | x.1 ∈ uniformSuccess r s (f x.2)} ≤
        K*(1+(Real.log (2+Γ*s))^(((r-1:ℕ):ℝ)⁻¹)+((D:ℝ)*(Γ*s))^((r:ℝ)⁻¹)) := by
  classical
  obtain ⟨K,hK,hfix⟩ := uniform_fixed_degree_bound r hr p hp hp'
  refine ⟨K,hK,?_⟩
  intro V Ω _ _ ν _ s D Γ hΓ P hd μ f hm hbudget
  let A : Set ((UniformEdge V r → Bool) × Ω) := {x | x.1 ∈ uniformSuccess r s (f x.2)}
  have hA : MeasurableSet A := by
    have eq : A = ⋃ S : Finset V, ({x | S.card = s} ∩
      (Prod.fst ⁻¹' absentOn (inducedEdges S r)) ∩ ⋂ i : V, {x | i ∈ S → 1 ≤ f x.2 i x.1}) := by
      ext x
      simp [A,uniformSuccess,and_assoc]
    rw [eq]
    refine MeasurableSet.iUnion fun S => ((MeasurableSet.const _).inter
       ((Set.toFinite _).measurableSet.preimage measurable_fst)).inter
       (MeasurableSet.iInter fun i => ?_)
    by_cases hi : i ∈ S
    · simpa [hi] using measurableSet_le measurable_const (hm i)
    · simp [hi]
  let F := fun x : (UniformEdge V r → Bool) × Ω => ∑ i, f x.2 i x.1 ^ 2
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun i _ => (hm i).pow_const _
  apply average_joint_search μ ν A hA F hFm (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    s D (Γ*s) K _ _ (Nat.cast_nonneg _) (mul_nonneg hΓ (Nat.cast_nonneg _)) hK.le
    (by positivity) ((inv_le_one₀ (by exact_mod_cast (show 0 < r-1 by omega))).mpr
      (by exact_mod_cast (show 1 ≤ r-1 by omega))) (by positivity)
    ((inv_le_one₀ (by exact_mod_cast (show 0 < r by omega))).mpr (by exact_mod_cast (show 1 ≤ r by omega)))
    hbudget
  intro w
  dsimp only [F]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact hfix s D (P w) (hd w)

end CliqueSearch.Hypergraph
