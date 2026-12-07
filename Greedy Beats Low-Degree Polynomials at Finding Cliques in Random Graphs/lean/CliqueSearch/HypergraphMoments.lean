import CliqueSearch.HypergraphOverlap
import CliqueSearch.Moments

/-! Exact joint probabilities and factorial moments of the count of retained
independent sets in a uniform hypergraph block. The parameter p in this
module denotes the probability that an admissible hyperedge is absent. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory ProbabilityTheory Classical
open scoped BigOperators ENNReal

abbrev vacantLaw (r n : ℕ) (p : unitInterval) := edgeLaw (UniformEdge (Fin n) r) (unitInterval.symm p)

abbrev sampleLaw {n : ℕ} (r : ℕ) (p ρ : unitInterval) (U : Finset (Finset (Fin n))) :=
  (vacantLaw r n p).prod (setBernoulli (↑U : Set (Finset (Fin n))) ρ)

def retained {n : ℕ} (r : ℕ) (U : Finset (Finset (Fin n)))
    (ω : UniformGraph r n × Set (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter (fun S => S ∈ ω.2 ∧ ω.1 ∈ absentOn (inducedEdges S r))

private theorem prob_retained {α : Type*} (ρ : unitInterval) (U T : Finset α) (hT : T ⊆ U) :
    ProbabilityTheory.setBernoulli (↑U : Set α) ρ {R | ∀ x ∈ T, x ∈ R} =
      (unitInterval.toNNReal ρ : ℝ≥0∞)^T.card := by
  classical
  rw [ProbabilityTheory.setBernoulli_apply']
  have cylinder : (fun f : α → Prop => {x | f x}) ⁻¹' {R : Set α | ∀ x ∈ T, x ∈ R} =
      Set.pi (↑T : Set α) (fun _ => {True}) := by ext f; simp
  rw [cylinder, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.singleton _]
  calc
    _ = ∏ _x ∈ T, (unitInterval.toNNReal ρ : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [hT hx, Measure.add_apply, Measure.smul_apply]
    _ = _ := by simp

theorem joint_retained {n : ℕ} (j : ℕ) (p ρ : unitInterval) (U T : Finset (Finset (Fin n)))
    (hT : T ⊆ U) :
    (sampleLaw j p ρ U).real {ω | T ⊆ retained j U ω} =
      (p : ℝ)^(T.biUnion (fun S => inducedEdges S j)).card * (ρ : ℝ)^T.card := by
  classical
  let F := T.biUnion (fun S => inducedEdges S j)
  have heq : {ω | T ⊆ retained j U ω} =
      absentOn F ×ˢ {R | ∀ S ∈ T, S ∈ R} := by
    ext ⟨g,R⟩
    constructor
    · intro h
      refine ⟨?_,fun S hs => (Finset.mem_filter.mp (h hs)).2.1⟩
      intro e he
      obtain ⟨S,hs,heS⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp (h hs)).2.2 e heS
    · rintro ⟨he,hR⟩ S hs
      exact Finset.mem_filter.mpr ⟨hT hs,hR S hs,fun e heS =>
        he e (Finset.mem_biUnion.mpr ⟨S,hs,heS⟩)⟩
  rw [heq,measureReal_prod_prod,prob_absentOn,measureReal_def,prob_retained ρ U T hT]
  simp [unitInterval.symm,F]

theorem retained_extension {n : ℕ} (j : ℕ) (p ρ : unitInterval) (U T : Finset (Finset (Fin n)))
    (S A : Finset (Fin n)) (hT : T ⊆ U) (hSU : S ∈ U) (hST : S ∉ T)
    (hA : ∀ R ∈ T,R ⊆ A) :
    (sampleLaw j p ρ U).real {ω | insert S T ⊆ retained j U ω} ≤
      (sampleLaw j p ρ U).real {ω | T ⊆ retained j U ω} * ρ *
        (p:ℝ)^(S.card.choose j - (S∩A).card.choose j) := by
  classical
  let F := T.biUnion (fun R => inducedEdges R j)
  have hF : F ⊆ inducedEdges A j := by
    intro e he
    obtain ⟨R,hR,heR⟩ := Finset.mem_biUnion.mp he
    exact mem_inducedEdges.mpr ((mem_inducedEdges.mp heR).trans (hA R hR))
  let d := S.card.choose j - (S∩A).card.choose j
  have hpow : (p:ℝ)^(inducedEdges S j ∪ F).card ≤ (p:ℝ)^(F.card+d) := by
    apply pow_le_pow_of_le_one p.2.1 p.2.2
    rw [Finset.union_comm]
    exact forced_union_lower j A S F hF
  rw [joint_retained j p ρ U (insert S T) (Finset.insert_subset hSU hT),
    joint_retained j p ρ U T hT,Finset.biUnion_insert,Finset.card_insert_of_notMem hST]
  calc
    _ ≤ (p:ℝ)^(F.card+d) * (ρ:ℝ)^(T.card+1) :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg ρ.2.1 _)
    _ = _ := by rw [pow_add,pow_succ];dsimp [F,d];ring

theorem retained_first_moment {n s : ℕ} (j : ℕ) (p ρ : unitInterval) (V : Finset (Fin n)) :
    (∫ ω, ((retained j (V.powersetCard s) ω).card : ℝ)
      ∂sampleLaw j p ρ (V.powersetCard s)) = V.card.choose s * (p : ℝ)^(s.choose j) * ρ := by
  classical
  let U := V.powersetCard s
  let ν := sampleLaw j p ρ U
  have : IsProbabilityMeasure ν := by dsimp [ν, sampleLaw]; infer_instance
  let E := fun S : Finset (Fin n) => {ω | {S} ⊆ retained j U ω}
  have hmeas (S) : MeasurableSet (E S) := (Set.toFinite _).measurableSet
  have ecard (ω : UniformGraph j n × Set (Finset (Fin n))) : ((retained j U ω).card : ℝ) =
      ∑ S ∈ U, (E S).indicator (1 : UniformGraph j n × Set (Finset (Fin n)) → ℝ) ω := by
    calc
      _ = ∑ S ∈ U, if S ∈ ω.2 ∧ ω.1 ∈ absentOn (inducedEdges S j) then (1:ℝ) else 0 := by
        simp [retained, Finset.sum_boole]
      _ = _ := by
        apply Finset.sum_congr rfl; intro S hS
        simp [E, retained, hS, Set.indicator]
  change (∫ ω, ((retained j U ω).card : ℝ) ∂ν) = _
  simp_rw [ecard]
  rw [integral_finsetSum U (μ := ν)
    (f := fun S => (E S).indicator (1 : UniformGraph j n × Set (Finset (Fin n)) → ℝ))
    (fun i _ => (integrable_const (1:ℝ)).indicator (hmeas i))]
  calc
    _ = ∑ _S ∈ U, (p : ℝ)^(s.choose j) * ρ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [integral_indicator_one (hmeas S), show ν.real (E S) = _ from
        joint_retained j p ρ U {S} (by simpa using hS)]
      simp [card_inducedEdges, (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp [U]; ring

/-- Factorial moments through any fixed order L, under its finite overlap condition. -/
theorem uniform_factorial_moments {n s L : ℕ} (j : ℕ) (hj : 0 < j) (p ρ : unitInterval) (V : Finset (Fin n))
    (hs0 : 0 < s) (hs : s ≤ V.card) (q : ℝ) (hq : 0 ≤ q)
    (hbudget : 1 ≤ (p : ℝ)^(s.choose j)*q^s)
    (hsmall : (L:ℝ)*(s:ℝ)*s*q ≤ (V.card : ℝ)/2) (k : ℕ) (hk : k+1 ≤ L) :
    let r := (V.card.choose s : ℝ)*(p : ℝ)^(s.choose j)*ρ
    (∫ ω, ((retained j (V.powersetCard s) ω).card.descFactorial (k+1) : ℝ)
       ∂sampleLaw j p ρ (V.powersetCard s)) ≤ r*(2*r)^k := by
  classical
  let U := V.powersetCard s
  let ν := sampleLaw j p ρ U
  let Z := retained j U
  let r := (V.card.choose s : ℝ)*(p : ℝ)^(s.choose j)*ρ
  have : IsProbabilityMeasure ν := by dsimp [ν,sampleLaw]; infer_instance
  have nonneg : 0 ≤ r := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)) ρ.2.1
  have hZ : ∀ ω, Z ω ⊆ U := fun _ => Finset.filter_subset ..
  have hm (T : Finset (Finset (Fin n))) : MeasurableSet {ω | T ⊆ Z ω} := (Set.toFinite _).measurableSet
  change (∫ ω, ((Z ω).card.descFactorial (k+1) : ℝ) ∂ν) ≤ r*(2*r)^k
  apply factorial_moments_of_extensions ν U Z hZ hm L (by positivity) _ _ k hk
  · calc
      _ = ∑ _S ∈ U, (p : ℝ)^(s.choose j)*ρ := by
        apply Finset.sum_congr rfl
        intro S hS
        have h := joint_retained j p ρ U {S} (by simpa using hS)
        simpa [ν,Z,card_inducedEdges,(Finset.mem_powersetCard.mp hS).2] using h
      _ ≤ _ := by simp [r,U]; linarith
  · intro T hT hlen
    let A := T.biUnion id
    have cover (R) (hR : R ∈ T) : R ⊆ A := fun v hv => Finset.mem_biUnion.mpr ⟨R,hR,hv⟩
    have hAV : A ⊆ V := by
      intro v hv
      obtain ⟨R,hR,hvR⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_powersetCard.mp (hT hR)).1 hvR
    have cardA : A.card ≤ L*s := calc
      _ ≤ ∑ R ∈ T, R.card := Finset.card_biUnion_le
      _ = T.card*s := by
        rw [Finset.sum_congr rfl (fun R hR => (Finset.mem_powersetCard.mp (hT hR)).2)]
        simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have cardR : (A.card:ℝ) ≤ (L:ℝ)*s := by exact_mod_cast cardA
    have small : (A.card:ℝ)*s*q ≤ (V.card:ℝ)/2 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cardR (Nat.cast_nonneg _)) hq).trans hsmall
    let w := ν.real {ω | T ⊆ Z ω}
    let a := w*ρ*(p:ℝ)^(s.choose j)
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg measureReal_nonneg ρ.2.1) (pow_nonneg p.2.1 _)
    have ext (S) (hS : S ∈ U \ T) : ν.real {ω | insert S T ⊆ Z ω} ≤ a*q^(S∩A).card := by
      obtain ⟨hSU,hST⟩ := Finset.mem_sdiff.mp hS
      have hc := (Finset.mem_powersetCard.mp hSU).2
      have h1 := retained_extension j p ρ U T S A hT hSU hST cover
      rw [hc] at h1
      have ht : (S∩A).card ≤ s := hc ▸ Finset.card_le_card Finset.inter_subset_left
      have h2 := uniform_overlap_penalty hj hs0 ht (p:ℝ) q p.2.1 p.2.2 hq hbudget
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg measureReal_nonneg ρ.2.1)).trans_eq
        (mul_assoc _ _ _).symm)
    calc
      _ ≤ ∑ S ∈ U \ T, a*q^(S∩A).card := Finset.sum_le_sum ext
      _ ≤ ∑ S ∈ U, a*q^(S∩A).card := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg ha (pow_nonneg hq _))
      _ ≤ a*(2*(V.card.choose s:ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_overlap_powers V A hAV hs (hs0.trans_le hs) q hq small) ha
      _ = _ := by dsimp [a,w,r]; ring

end CliqueSearch.Hypergraph
