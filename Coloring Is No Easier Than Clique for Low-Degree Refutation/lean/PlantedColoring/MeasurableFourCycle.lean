import PlantedColoring.FourCycle
import PlantedColoring.GraphLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Signed four-cycle moments on an arbitrary probability space of vertex
labels. A color cell can have mass zero, and the kernel restriction inside
a cell is only imposed almost everywhere. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace PlantedColoring.MeasurableFourCycle

private theorem int_bdd {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    {f : A → ℝ} (hm : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) : Integrable f ν :=
  (integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ (fun x => by simpa using hb x))

private theorem mul_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num)

private theorem sq_integral {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (f : A → ℝ) (hf : Integrable f ν) (hf2 : Integrable (fun x => f x ^ 2) ν)
    (hν : 0 < ν.real univ) :
    (∫ x, f x ∂ν)^2 ≤ ν.real univ * ∫ x, f x^2 ∂ν := by
  let t := ν.real univ
  let a := ∫ x, f x ∂ν
  have pos : 0 ≤ ∫ x, (t*f x-a)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have eq (x : A) : (t*f x-a)^2 = (t^2*f x^2-(2*t*a)*f x)+a^2 := by ring
  simp_rw [eq] at pos
  have left : Integrable (fun x => t^2*f x^2-(2*t*a)*f x) ν :=
    (hf2.const_mul (t^2)).sub (hf.const_mul (2*t*a))
  rw [integral_add left (integrable_const (a^2)),
    integral_sub (hf2.const_mul (t^2)) (hf.const_mul (2*t*a)),integral_const_mul,integral_const_mul,integral_const,
    smul_eq_mul] at pos
  change a^2 ≤ t * ∫ x, f x^2 ∂ν
  apply (mul_le_mul_iff_right₀ hν).mp
  change t*a^2 ≤ t*(t*∫ x, f x^2 ∂ν)
  change 0 ≤ t^2*(∫ x, f x^2 ∂ν)-2*t*a*a+t*a^2 at pos
  linear_combination pos

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrate over two independently sampled intermediate vertices after
fixing the two opposite vertices of the cycle. -/
def gram (μ : Measure Ω) (K : Ω × Ω → ℝ) (a : Ω × Ω) : ℝ :=
  ∫ y, K (a.1,y)*K (a.2,y) ∂μ

/-- Four independent labels with successive edges x-y-z-t-x. The outer
product groups opposite vertices. -/
def cycleMoment (μ : Measure Ω) (K : Ω × Ω → ℝ) : ℝ :=
  ∫ a : (Ω × Ω) × (Ω × Ω),
    (K (a.1.1,a.2.1)*K (a.2.1,a.1.2))*(K (a.1.2,a.2.2)*K (a.2.2,a.1.1))
    ∂(μ.prod μ).prod (μ.prod μ)

private theorem gm (μ : Measure Ω) [IsFiniteMeasure μ] {K : Ω × Ω → ℝ} (hm : Measurable K) :
    Measurable (gram μ K) := by
  have hh : Measurable (fun p : (Ω × Ω) × Ω => K (p.1.1,p.2)*K (p.1.2,p.2)) := by fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

private theorem gb (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ}
    (hb : ∀ a, |K a| ≤ 1) (a : Ω × Ω) : |gram μ K a| ≤ 1 := by
  have hh := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => K (a.1,y)*K (a.2,y))
    (C := 1) (ae_of_all _ fun y => by simpa using mul_bound (hb (a.1,y)) (hb (a.2,y)))
  simpa [gram] using hh

/-- Fubini's identity for the actual fourfold signed kernel integral. -/
theorem cycle_eq_gram (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y)=K (y,x)) :
    cycleMoment μ K = ∫ a, gram μ K a ^ 2 ∂μ.prod μ := by
  unfold cycleMoment
  rw [integral_prod _ (int_bdd _ (by fun_prop)
    (fun a => mul_bound (mul_bound (hb _) (hb _)) (mul_bound (hb _) (hb _))))]
  apply integral_congr_ae; apply ae_of_all; intro a
  change (∫ b, (K (a.1,b.1)*K (b.1,a.2))*(K (a.2,b.2)*K (b.2,a.1)) ∂μ.prod μ) = gram μ K a ^ 2
  rw [integral_prod_mul (fun y => K (a.1,y)*K (y,a.2)) (fun y => K (a.2,y)*K (y,a.1)),sq]
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun y => by dsimp; rw [hsym y a.2])
  · exact integral_congr_ae (ae_of_all _ fun y => by dsimp; rw [hsym y a.1,mul_comm])

private theorem gram_rectangle (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Ω × Ω → ℝ) (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) :
    (∫ a, gram μ K a ∂ν.prod ν) = ∫ y, (∫ x, K (x,y) ∂ν)^2 ∂μ := by
  unfold gram
  have hi : Integrable (Function.uncurry (fun (a : Ω × Ω) (y : Ω) => K (a.1,y)*K (a.2,y))) ((ν.prod ν).prod μ) :=
    int_bdd _ (by unfold Function.uncurry; fun_prop) (fun a => mul_bound (hb (a.1.1,a.2)) (hb (a.1.2,a.2)))
  rw [integral_integral_swap hi]
  apply integral_congr_ae; apply ae_of_all; intro y
  simpa only [sq] using integral_prod_mul (μ := ν) (ν := ν) (fun x => K (x,y)) (fun x => K (x,y))

/-- The fourth power of each cell mass is bounded by the integral of the
squared two-edge kernel over that cell's square. -/
theorem cell_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y)=K (y,x))
    (A : Set Ω) (hA : ∀ᵐ a ∂(μ.prod μ).restrict (A ×ˢ A), K a = -1) :
    (μ.real A)^4 ≤ ∫ a in A ×ˢ A, gram μ K a ^ 2 ∂μ.prod μ := by
  let p := μ.real A
  let ν := μ.restrict A
  have hp : 0 ≤ p := measureReal_nonneg
  have gm2 := int_bdd (μ.prod μ) ((gm μ hm).pow_const 2)
    (fun a => by simpa [sq] using mul_bound (gb μ hb a) (gb μ hb a))
  have hh : ∀ᵐ y ∂ν, (∫ x, K (x,y) ∂ν) = -p := by
    rw [← Measure.prod_restrict] at hA
    filter_upwards [Measure.ae_ae_of_ae_prod hA] with y hy
    have eq : (fun x => K (x,y)) =ᵐ[ν] (fun _ => (-1:ℝ)) := by
      filter_upwards [hy] with x hx; rw [hsym x y]; exact hx
    rw [integral_congr_ae eq,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  have hbound (y : Ω) : |∫ x, K (x,y) ∂ν| ≤ p := by
    simpa [ν,p] using norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => K (x,y)) (C := 1)
      (ae_of_all _ fun x => by simpa using hb (x,y))
  have gmeas : Measurable (fun y => ∫ x, K (x,y) ∂ν) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  have hi := int_bdd μ (gmeas.pow_const 2) (b := p^2) (fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound y) _)
  have hmass : p^3 ≤ ∫ a, gram μ K a ∂ν.prod ν := by
    rw [gram_rectangle _ _ K hm hb]
    calc
      p^3 = ∫ _ : Ω, (-p)^2 ∂ν := by simp [ν,p,integral_const,smul_eq_mul]; ring
      _ = ∫ y, (∫ x, K (x,y) ∂ν)^2 ∂ν := integral_congr_ae (hh.mono fun _ h => congrArg (fun z : ℝ => z^2) h.symm)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hi
  by_cases hp0 : p=0
  · change p^4 ≤ _; rw [hp0,zero_pow (by decide : 4≠0)]
    exact integral_nonneg fun _ => sq_nonneg _
  have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
  have hsize : (ν.prod ν).real univ = p^2 := by
    rw [show (univ : Set (Ω × Ω)) = univ ×ˢ univ from (univ_prod_univ).symm,measureReal_prod_prod]
    simp [ν,p,sq]
  rw [← Measure.prod_restrict]
  apply (mul_le_mul_iff_right₀ (pow_pos hp' 2)).mp
  calc
    _ = (p^3)^2 := by change p^2 * p^4 = _; ring
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hp _) hmass 2
    _ ≤ (ν.prod ν).real univ * ∫ a, gram μ K a^2 ∂ν.prod ν := sq_integral _ _
      (int_bdd _ (gm μ hm) (gb μ hb)) (by rw [Measure.prod_restrict]; exact gm2.integrableOn)
      (hsize ▸ pow_pos hp' _)
    _ = _ := by rw [hsize]

/-- The signed four-cycle obstruction for every probability space of labels,
including nonatomic spaces, and every measurable partition into k cells. -/
theorem measurable_kernel {k : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hm : Measurable K) (hb : ∀ a, |K a| ≤ 1) (hsym : ∀ x y, K (x,y)=K (y,x))
    (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : ⋃ i, A i = univ)
    (hin : ∀ i, ∀ᵐ a ∂(μ.prod μ).restrict (A i ×ˢ A i), K a = -1) :
    1/(k:ℝ)^3 ≤ cycleMoment μ K := by
  have hmass := measureReal_iUnion_fintype (μ := μ) hd hA
  rw [hu] at hmass
  simp at hmass
  have hlow := FourCycle.mass_fourth (fun i => μ.real (A i)) (fun _ => measureReal_nonneg) hmass.symm
  rw [cycle_eq_gram μ K hm hb hsym]
  apply hlow.trans
  let R (i : Fin k) := A i ×ˢ A i
  have hr : ∀ i, MeasurableSet (R i) := fun i => (hA i).prod (hA i)
  have hdis : Pairwise (Function.onFun Disjoint R) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun a ha hh => (Set.disjoint_left.mp (hd hij)) ha.1 hh.1)
  have hi := int_bdd (μ.prod μ) ((gm μ hm).pow_const 2)
    (fun a => by simpa [sq] using mul_bound (gb μ hb a) (gb μ hb a))
  calc
    _ ≤ ∑ i, ∫ a in R i, gram μ K a ^ 2 ∂μ.prod μ :=
      Finset.sum_le_sum fun i _ => cell_bound μ K hm hb hsym (A i) (hin i)
    _ = ∫ a in ⋃ i, R i, gram μ K a ^ 2 ∂μ.prod μ :=
      (integral_iUnion_fintype hr hdis (fun _ => hi.integrableOn)).symm
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hi

/-- The four coordinates of the conditional independent edge-sign law in
cyclic order. -/
def edgeMeans (K : Ω × Ω → ℝ) (a : (Ω × Ω) × (Ω × Ω)) (i : Fin 4) : ℝ :=
  if i=0 then K (a.1.1,a.2.1) else if i=1 then K (a.2.1,a.1.2)
  else if i=2 then K (a.1.2,a.2.2) else K (a.2.2,a.1.1)

omit [MeasurableSpace Ω] in
private theorem edgeMeans_bound {K : Ω × Ω → ℝ} (hb : ∀ a, |K a| ≤ 1)
    (a : (Ω × Ω) × (Ω × Ω)) (i : Fin 4) : |edgeMeans K a i| ≤ 1 := by
  unfold edgeMeans; split_ifs <;> exact hb _

/-- First draw four vertex labels independently, then draw four independent
signed edges conditional on those labels, and take their product expectation. -/
def sampledMoment (μ : Measure Ω) (K : Ω × Ω → ℝ) (hb : ∀ a, |K a| ≤ 1) :=
  ∫ a, Fourier.moment (GraphLaw.independent (edgeMeans K a) (edgeMeans_bound hb a)) Finset.univ
    ∂(μ.prod μ).prod (μ.prod μ)

theorem sampled_eq_cycle (μ : Measure Ω) (K : Ω × Ω → ℝ) (hb : ∀ a, |K a| ≤ 1) :
    sampledMoment μ K hb = cycleMoment μ K := by
  unfold sampledMoment cycleMoment
  apply integral_congr_ae; apply ae_of_all; intro a
  simp [GraphLaw.independent_moment,Fin.prod_univ_succ,edgeMeans]
  ring

/-- The signed conditional edge mean for a probability-valued graphon. -/
def signed (W : Ω × Ω → ℝ) (a : Ω × Ω) := 2*W a-1

omit [MeasurableSpace Ω] in
theorem signed_bound {W : Ω × Ω → ℝ} (hw : ∀ a, W a ∈ Icc 0 1) (a) : |signed W a| ≤ 1 := by
  have ⟨h0,h1⟩ := hw a; unfold signed; rw [abs_le]; constructor <;> linarith

/-- The actual expected product of four random edge signs for a measurable
graphon, with arbitrary atom masses or a nonatomic label space. -/
theorem graphon {k : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω × Ω → ℝ)
    (hm : Measurable W) (hw : ∀ a, W a ∈ Icc 0 1) (hsym : ∀ x y, W (x,y)=W (y,x))
    (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : ⋃ i, A i = univ)
    (hin : ∀ i, ∀ᵐ a ∂(μ.prod μ).restrict (A i ×ˢ A i), W a=0) :
    1/(k:ℝ)^3 ≤ sampledMoment μ (signed W) (signed_bound hw) := by
  rw [sampled_eq_cycle]
  apply measurable_kernel μ (signed W) (by unfold signed; fun_prop) (signed_bound hw)
    (fun x y => by simp only [signed,hsym x y]) A hA hd hu
  intro i
  filter_upwards [hin i] with a ha; simp [signed,ha]

/-- The fourth moment is bounded in absolute value by one, uniformly in
the measurable kernel. This also justifies integrability for mixtures. -/
theorem abs_cycle_le (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ}
    (hb : ∀ a, |K a| ≤ 1) : |cycleMoment μ K| ≤ 1 := by
  let f (a : (Ω × Ω) × (Ω × Ω)) := (K (a.1.1,a.2.1)*K (a.2.1,a.1.2))*
    (K (a.1.2,a.2.2)*K (a.2.2,a.1.1))
  have h (a) : ‖f a‖ ≤ 1 := by
    simpa [f] using mul_bound (mul_bound (hb (a.1.1,a.2.1)) (hb (a.2.1,a.1.2)))
      (mul_bound (hb (a.1.2,a.2.2)) (hb (a.2.2,a.1.1)))
  simpa [cycleMoment,f] using norm_integral_le_of_norm_le_const
    (μ := (μ.prod μ).prod (μ.prod μ)) (f := f) (C := 1) (ae_of_all _ h)

theorem measurable_cycle {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Θ → Ω × Ω → ℝ) (hm : Measurable (Function.uncurry K)) :
    Measurable (fun t => cycleMoment μ (K t)) := by
  let B := Θ × ((Ω × Ω) × (Ω × Ω))
  have mapK (t : B → Θ) (x y : B → Ω)
      (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
      Measurable (fun b => K (t b) (x b,y b)) := hm.comp (ht.prodMk (hx.prodMk hy))
  let f (b : Θ × ((Ω × Ω) × (Ω × Ω))) :=
    (K b.1 (b.2.1.1,b.2.2.1)*K b.1 (b.2.2.1,b.2.1.2))*
    (K b.1 (b.2.1.2,b.2.2.2)*K b.1 (b.2.2.2,b.2.1.1))
  have hf : Measurable f := by
    unfold f
    apply Measurable.mul <;> apply Measurable.mul <;> apply mapK <;> fun_prop
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- The labels and their law may depend on the mixture parameter. Only
measurability of the resulting scalar moment is needed to average it. -/
theorem mixture {Θ : Type*} [MeasurableSpace Θ] (τ : Measure Θ) [IsProbabilityMeasure τ]
    {k : ℕ} (Ω : Θ → Type*) [∀ t, MeasurableSpace (Ω t)] (μ : (t : Θ) → Measure (Ω t))
    [∀ t, IsProbabilityMeasure (μ t)] (K : (t : Θ) → Ω t × Ω t → ℝ)
    (hm : ∀ t, Measurable (K t)) (hb : ∀ t a, |K t a| ≤ 1)
    (hsym : ∀ t x y, K t (x,y)=K t (y,x))
    (A : (t : Θ) → Fin k → Set (Ω t)) (hA : ∀ t i, MeasurableSet (A t i))
    (hd : ∀ t, Pairwise (Function.onFun Disjoint (A t))) (hu : ∀ t, ⋃ i, A t i = univ)
    (hin : ∀ t i, ∀ᵐ a ∂((μ t).prod (μ t)).restrict (A t i ×ˢ A t i), K t a = -1)
    (hmeas : AEStronglyMeasurable (fun t => cycleMoment (μ t) (K t)) τ) :
    1/(k:ℝ)^3 ≤ ∫ t, cycleMoment (μ t) (K t) ∂τ := by
  have hi : Integrable (fun t => cycleMoment (μ t) (K t)) τ :=
    (integrable_const (1:ℝ)).mono' hmeas (ae_of_all _ fun t => by simpa using abs_cycle_le (μ t) (hb t))
  have h := integral_mono (μ := τ) (integrable_const (1/(k:ℝ)^3)) hi
    (fun t => measurable_kernel (μ t) (K t) (hm t) (hb t) (hsym t) (A t) (hA t) (hd t) (hu t) (hin t))
  simpa using h

/-- The basic coloring model forbids same-color edges and flips fair coins
between colors, giving signed conditional mean -1 or 0, respectively. -/
def colorKernel (k : ℕ) (a : Fin k × Fin k) : ℝ := if a.1 = a.2 then -1 else 0

private theorem color_bound (k : ℕ) (a : Fin k × Fin k) : |colorKernel k a| ≤ 1 := by
  unfold colorKernel; split_ifs <;> norm_num

private theorem sift {k : ℕ} (μ : Measure (Fin k)) (i : Fin k) (c : ℝ) :
    (∫ x, if x=i then c else 0 ∂μ) = μ.real {i}*c := by
  simpa only [Set.indicator,Set.mem_singleton_iff,smul_eq_mul] using
    integral_indicator_const (μ := μ) c (measurableSet_singleton i)

/-- For k equally likely colors the signed four-cycle moment is exactly
k⁻³. This is an equality for the conditional independent-edge model. -/
theorem uniform_colors (k : ℕ) (μ : Measure (Fin k)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, μ.real {i} = 1/(k:ℝ)) :
    sampledMoment μ (colorKernel k) (color_bound k) = 1/(k:ℝ)^3 := by
  classical
  have hm : Measurable (colorKernel k) := Measurable.of_discrete
  have hsym (x y : Fin k) : colorKernel k (x,y) = colorKernel k (y,x) := by
    simp only [colorKernel,eq_comm]
  have hgram (x z : Fin k) : gram μ (colorKernel k) (x,z) = if z=x then 1/(k:ℝ) else 0 := by
    unfold gram
    by_cases hz : z=x
    · subst z
      have hh (y : Fin k) : colorKernel k (x,y)*colorKernel k (x,y) = if y=x then 1 else 0 := by
        by_cases h : y=x
        · subst y; simp [colorKernel]
        · simp [colorKernel,h,Ne.symm h]
      simp_rw [hh]; simp [sift,hμ]
    · have hh (y : Fin k) : colorKernel k (x,y)*colorKernel k (z,y) = 0 := by
        by_cases h : x=y
        · subst y; simp [colorKernel,hz]
        · simp [colorKernel,h]
      simp [hh,hz]
  rw [sampled_eq_cycle,cycle_eq_gram μ _ hm (color_bound k) hsym]
  have hi := int_bdd (μ.prod μ) ((gm μ hm).pow_const 2)
    (fun a => by simpa [sq] using mul_bound (gb μ (color_bound k) a) (gb μ (color_bound k) a))
  rw [integral_prod _ hi]
  have inn (x : Fin k) : (∫ z, gram μ (colorKernel k) (x,z)^2 ∂μ) = 1/(k:ℝ)^3 := by
    have hh (z : Fin k) : gram μ (colorKernel k) (x,z)^2 =
        if z=x then (1/(k:ℝ))^2 else 0 := by rw [hgram]; split_ifs <;> simp
    simp_rw [hh]; rw [sift,hμ]; ring
  simp only [inn,integral_const,smul_eq_mul]
  simp

end PlantedColoring.MeasurableFourCycle
