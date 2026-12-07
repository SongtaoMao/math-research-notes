import PlantedColoring.MeasurableFourCycle
import PlantedColoring.CycleCount
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! The graphon construction on an entire labeled host. Its every four-cycle
has the same marginal as the signed four-cycle computed using four labels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped BigOperators ENNReal
namespace PlantedColoring.GraphonLaw
open Fourier GraphLaw MomentMap MeasurableFourCycle
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev labelMeasure (n : ℕ) (μ : Measure Ω) := Measure.pi (fun _ : Fin n => μ)
abbrev pairMeasure (μ : Measure Ω) := (μ.prod μ).prod (μ.prod μ)

private def pack (a : (Ω × Ω) × (Ω × Ω)) : Fin 4 → Ω :=
  ![a.1.1,a.1.2,a.2.1,a.2.2]

private def unpack (c : Fin 4 → Ω) := ((c 0,c 1),(c 2,c 3))

private theorem pack_meas : Measurable (@pack Ω) := by
  apply measurable_pi_lambda; intro i; fin_cases i <;> dsimp [pack] <;> fun_prop

private theorem pack_preserves (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving pack (pairMeasure μ) (labelMeasure 4 μ) := by
  refine ⟨pack_meas,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply pack_meas (MeasurableSet.univ_pi hs)]
  have hh : pack ⁻¹' (univ.pi s) = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext a
    change (∀ i ∈ (univ : Set (Fin 4)), pack a i ∈ s i) ↔ _
    simp only [mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h; exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩
    · intro h i; fin_cases i
      · exact h.1.1
      · exact h.1.2
      · exact h.2.1
      · exact h.2.2
  rw [hh]
  simp only [pairMeasure,Measure.prod_prod,Fin.prod_univ_four]
  ring

private theorem unpack_preserves (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving unpack (labelMeasure 4 μ) (pairMeasure μ) := by
  have hm : Measurable (@unpack Ω) := by unfold unpack; fun_prop
  refine ⟨hm,?_⟩
  rw [← (pack_preserves μ).map_eq, Measure.map_map hm pack_meas]
  exact Measure.map_id

/-- Distinct vertices selected without replacement from the host index set
have *independent* labels under its product measure. -/
theorem select_preserves {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (j : Fin 4 ↪ Fin n) :
    MeasurePreserving (fun c : Fin n → Ω => fun i => c (j i)) (labelMeasure n μ) (labelMeasure 4 μ) := by
  have hi : iIndepFun (fun (i : Fin n) (c : Fin n → Ω) => c i) (labelMeasure n μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := hi.precomp j.injective
  have hm (i : Fin 4) : Measurable (fun c : Fin n → Ω => c (j i)) := measurable_pi_apply _
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  have he := h.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
  apply he.trans
  congr 1; funext i; exact (measurePreserving_eval (fun _ : Fin n => μ) (j i)).map_eq

def edgeMean {n : ℕ} (K : Ω × Ω → ℝ) (c : Fin n → Ω) (e : Edge (Fin n)) :=
  K (c e.val.1,c e.val.2)

private def conditional {n : ℕ} (K : Ω × Ω → ℝ) (hb : ∀ a, |K a| ≤ 1) (c : Fin n → Ω) :=
  independent (edgeMean K c) (fun _ => hb _)

private theorem conditional_meas {n : ℕ} {K : Ω × Ω → ℝ} (hm : Measurable K)
    (hb : ∀ a, |K a| ≤ 1) (b : Cube (Edge (Fin n))) :
    Measurable (fun c => (conditional K hb c).mass b) := by
  change Measurable (fun c : Fin n → Ω => ∏ e : Edge (Fin n), weight (K (c e.val.1,c e.val.2)) (b e))
  apply Finset.measurable_prod; intro e _
  unfold weight; fun_prop

omit [MeasurableSpace Ω] in
private theorem av_mass {n : ℕ} (K : Ω × Ω → ℝ) (hb : ∀ a, |K a| ≤ 1)
    (b : Cube (Edge (Fin n))) (c : Fin n → Ω) : |(conditional K hb c).mass b| ≤ 1 := by
  let P := conditional K hb c
  rw [abs_of_nonneg (P.nonnegative b), ←P.total]
  exact Finset.single_le_sum (fun x _ => P.nonnegative x) (Finset.mem_univ b)

private theorem mass_int {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ}
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (b : Cube (Edge (Fin n))) :
    Integrable (fun c => (conditional K hb c).mass b) (labelMeasure n μ) :=
  (integrable_const (1:ℝ)).mono' (conditional_meas hm hb b).aestronglyMeasurable
    (ae_of_all _ fun c => by simpa using av_mass K hb b c)

/-- Sample all n vertex labels independently, then sample every edge with its
specified signed mean, independently conditional on the labels. -/
def law (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) : Law (Edge (Fin n)) where
  mass b := ∫ c, (conditional K hb c).mass b ∂labelMeasure n μ
  nonnegative b := integral_nonneg (fun c => (conditional K hb c).nonnegative b)
  total := by
    rw [← integral_finsetSum (μ := labelMeasure n μ) _ (fun b _ => mass_int μ hm hb b)]
    simp only [Law.total,integral_const]; simp

theorem moment_law {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (F : Finset (Edge (Fin n))) :
    moment (law n μ K hm hb) F = ∫ c, ∏ e ∈ F, edgeMean K c e ∂labelMeasure n μ := by
  unfold moment mean law
  simp only
  simp_rw [← integral_mul_const]
  rw [←integral_finsetSum _ (fun b _ => (mass_int μ hm hb b).mul_const (character F b))]
  apply integral_congr_ae; apply ae_of_all; intro c
  exact independent_moment (edgeMean K c) (fun _ => hb _) F

/-- The product of four oriented edge means in cyclic order for an arbitrary
choice j of four distinct host vertices. The tuples supplied to unpack
are indexed in the order first, opposite, second, fourth. -/
theorem integral_four {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω × Ω → ℝ) (hm : Measurable K) (j : Fin 4 ↪ Fin n) :
    (∫ c, (K (c (j 0),c (j 2))*K (c (j 2),c (j 1)))*
      (K (c (j 1),c (j 3))*K (c (j 3),c (j 0))) ∂labelMeasure n μ) = cycleMoment μ K := by
  have hp := (unpack_preserves μ).comp (select_preserves μ j)
  let g (a : (Ω × Ω) × (Ω × Ω)) := (K (a.1.1,a.2.1)*K (a.2.1,a.1.2))*
      (K (a.1.2,a.2.2)*K (a.2.2,a.1.1))
  have hg : Measurable g := by unfold g; fun_prop
  have hh := integral_map (μ := labelMeasure n μ) hp.measurable.aemeasurable (hg.aestronglyMeasurable)
  rw [hp.map_eq] at hh
  exact hh.symm

private def e4 (i j : Fin 4) (h : i<j) : Edge (Fin 4) := ⟨(i,j),h⟩

omit [MeasurableSpace Ω] in
private theorem std_product {n : ℕ} (K : Ω × Ω → ℝ) (hsym : ∀ x y, K (x,y) = K (y,x))
    (v : Fin 4 ↪ Fin n) (c : Fin n → Ω) :
    (∏ e ∈ (CycleCount.pattern 0).image (relabel v), edgeMean K c e) =
      (K (c (v 0),c (v 1))*K (c (v 1),c (v 2)))*
      (K (c (v 2),c (v 3))*K (c (v 3),c (v 0))) := by
  rw [Finset.prod_image (Equivariance.relabel_injective _).injOn]
  have hh (e : Edge (Fin 4)) : edgeMean K c (relabel v e) = K (c (v e.val.1),c (v e.val.2)) := by
    unfold edgeMean
    rcases Equivariance.relabel_endpoints v e with h|h <;> rw [h]
    exact hsym _ _
  simp_rw [hh]
  change (∏ e ∈ {e4 0 1 (by decide),e4 1 2 (by decide),e4 2 3 (by decide),e4 0 3 (by decide)},
    K (c (v e.val.1),c (v e.val.2))) = _
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  change K (c (v 0),c (v 1)) * (K (c (v 1),c (v 2)) * (K (c (v 2),c (v 3))*K (c (v 0),c (v 3)))) = _
  rw [hsym (c (v 0)) (c (v 3))]
  ring

/-- All injectively labeled copies of the standard undirected cycle give the
same four-label product law, even when the labeling reverses edge order. -/
theorem copy_moment {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y) = K (y,x))
    (v : Fin 4 ↪ Fin n) :
    moment (law n μ K hm hb) ((CycleCount.pattern 0).image (relabel v)) = sampledMoment μ K hb := by
  rw [moment_law,sampled_eq_cycle]
  simp_rw [std_product K hsym v]
  let swap := (Equiv.swap (1 : Fin 4) 2).toEmbedding
  simpa [swap, Equiv.swap_apply_def] using integral_four μ K hm (swap.trans v)

private theorem orbit (i : Fin 3) : ∃ p : Equiv.Perm (Fin 4),
    CycleCount.pattern i = (CycleCount.pattern 0).image (relabel p.toEmbedding) := by
  fin_cases i
  · exact ⟨Equiv.refl _,by decide⟩
  · exact ⟨Equiv.swap 2 3,by decide⟩
  · exact ⟨Equiv.swap 1 2,by decide⟩

/-- Every one of the three undirected cycles on every four-set of host vertices. -/
theorem cycle_marginal {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y) = K (y,x))
    {F : Finset (Edge (Fin n))} (hF : F ∈ CycleCount.cycles n) :
    moment (law n μ K hm hb) F = sampledMoment μ K hb := by
  obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hF
  let v := (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).toEmbedding
  change moment _ ((CycleCount.pattern i).image (relabel v)) = _
  obtain ⟨p,hp⟩ := orbit i
  rw [hp,Finset.image_image]
  have hh : relabel v ∘ relabel p.toEmbedding = relabel (p.toEmbedding.trans v) :=
    funext (Equivariance.relabel_comp _ _)
  rw [hh]
  exact copy_moment μ K hm hb hsym _

/-- Exact mean of the signed count on the n-vertex graph. -/
theorem expected_count {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y) = K (y,x)) :
    mean (law n μ K hm hb) (CycleCount.signedCount n) =
      (3*(n.choose 4 : ℝ))*sampledMoment μ K hb :=
  CycleCount.expectation _ (fun _ => cycle_marginal μ K hm hb hsym)

/-- The quantitative degree-four Fourier energy lower bound for the entire
host graph law, proved from the graphon's ordinary sampling assumptions. -/
theorem energy {k n D : ℕ} (hD : 4 ≤ D) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω × Ω → ℝ) (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1)
    (hsym : ∀ x y, K (x,y)=K (y,x)) (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : ⋃ i, A i = univ)
    (hin : ∀ i, ∀ᵐ a ∂(μ.prod μ).restrict (A i ×ˢ A i), K a = -1) :
    3 * (n.choose 4 : ℝ) / (k:ℝ)^6 ≤
      uniform (fun x => (projected (law n μ K hm hb) D x)^2)-1 := by
  have hh := CycleCount.energy_bound hD (law n μ K hm hb) (show 0 ≤ 1/(k:ℝ)^3 by positivity)
    (fun F hF => by
      rw [cycle_marginal μ K hm hb hsym hF,sampled_eq_cycle]
      exact measurable_kernel μ K hm hb hsym A hA hd hu hin)
  convert hh using 1; ring

omit [MeasurableSpace Ω] in
/-- The conditional probability of a present edge in the whole-host law. -/
theorem probability_of_edge (W : Ω × Ω → ℝ) (a : Ω × Ω) :
    weight (signed W a) false = W a := by simp [weight,signed,Fourier.sign]

/-- The four-cycle contribution for graphons specified by edge probabilities,
including the full n-vertex probability law on the left of the Fourier sum. -/
theorem graphon_energy {k n D : ℕ} (hD : 4 ≤ D) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω × Ω → ℝ) (hm : Measurable W) (hw : ∀ a, W a ∈ Icc 0 1)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : ⋃ i, A i = univ)
    (hin : ∀ i, ∀ᵐ a ∂(μ.prod μ).restrict (A i ×ˢ A i), W a = 0) :
    3 * (n.choose 4 : ℝ) / (k:ℝ)^6 ≤ uniform (fun x =>
      (projected (law n μ (signed W) (by unfold signed; fun_prop) (signed_bound hw)) D x)^2)-1 := by
  apply energy hD μ (signed W) _ (signed_bound hw) (fun x y => by simp only [signed,hsym x y]) A hA hd hu
  intro i; filter_upwards [hin i] with a ha; simp [signed,ha]

/-- The full n-vertex probability law may change with n, including its
underlying label space. Below n^(2/3) its degree-four energy diverges. -/
theorem graphon_diverges (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hsmall : (fun n => (k n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^(2/3:ℝ)))
    (O : ℕ → Type*) [∀ n, MeasurableSpace (O n)] (μ : (n : ℕ) → Measure (O n))
    [∀ n, IsProbabilityMeasure (μ n)] (K : (n : ℕ) → O n × O n → ℝ)
    (hm : ∀ n, Measurable (K n)) (hb : ∀ n a, |K n a| ≤ 1)
    (hsym : ∀ n x y, K n (x,y)=K n (y,x)) (A : (n : ℕ) → Fin (k n) → Set (O n))
    (hA : ∀ n i, MeasurableSet (A n i)) (hd : ∀ n, Pairwise (Function.onFun Disjoint (A n)))
    (hu : ∀ n, ⋃ i, A n i = univ)
    (hin : ∀ n i, ∀ᵐ a ∂((μ n).prod (μ n)).restrict (A n i ×ˢ A n i), K n a = -1) :
    Tendsto (fun n => uniform (fun x => (projected (law n (μ n) (K n) (hm n) (hb n)) 4 x)^2)-1)
      atTop atTop := by
  apply CycleCount.projected_diverges k hk hsmall
  exact Eventually.of_forall fun n F hF => by
    rw [cycle_marginal (μ n) (K n) (hm n) (hb n) (hsym n) hF,sampled_eq_cycle]
    exact measurable_kernel (μ n) (K n) (hm n) (hb n) (hsym n) (A n) (hA n) (hd n) (hu n) (hin n)

end PlantedColoring.GraphonLaw
