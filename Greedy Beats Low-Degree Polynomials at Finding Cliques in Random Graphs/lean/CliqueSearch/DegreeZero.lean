import CliqueSearch.Model
import Mathlib.Algebra.Ring.GeomSum

/-! # Fixed edge events and the graph-independent case -/

noncomputable section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace CliqueSearch

def containsEdges {n : ℕ} (T : Finset (Sym2 (Fin n))) : Set (Graph n) :=
  {G | ∀ e ∈ T, e ∈ G.edgeSet}

theorem measurableSet_containsEdges {n : ℕ} (T : Finset (Sym2 (Fin n))) :
    MeasurableSet (containsEdges T) := by
  apply measurableSet_setOfPred.mpr
  exact Measurable.forall fun e => measurable_const.imp
    ((measurable_set_mem e).comp SimpleGraph.measurable_edgeSet)

/-- A cylinder probability under Mathlib's actual binomial random graph law. -/
theorem prob_containsEdges {n : ℕ} (p : unitInterval) (T : Finset (Sym2 (Fin n)))
    (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    SimpleGraph.binomialRandom (Fin n) p (containsEdges T) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ T.card := by
  classical
  have hmeas := measurableSet_containsEdges T
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_apply SimpleGraph.measurable_fromEdgeSet hmeas,
      setBernoulli_apply']
  have cylinder : (fun f : Sym2 (Fin n) → Prop => {e | f e}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' containsEdges T) = Set.pi (↑T) (fun _ => {True}) := by
    ext f
    simp only [Set.mem_preimage, containsEdges, Set.mem_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff, eq_iff_iff, iff_true]
    exact ⟨fun h e he => (h e he).1, fun h e he => ⟨h e he, hT e he⟩⟩
  rw [cylinder, infinitePi_pi _ fun _ _ => MeasurableSet.singleton _]
  trans ∏ _e ∈ T, (unitInterval.toNNReal p : ℝ≥0∞)
  · apply Finset.prod_congr rfl
    intro e he
    have : e ∈ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ := hT e he
    simp [this, Measure.add_apply, Measure.smul_apply]
  · simp

private def star {n : ℕ} (H : Finset (Fin n)) (i : Fin n) : Finset (Sym2 (Fin n)) :=
  (H.erase i).map (Sym2.mkEmbedding i)

private theorem star_offDiag {n : ℕ} (H : Finset (Fin n)) (i : Fin n)
    (e : Sym2 (Fin n)) (he : e ∈ star H i) : ¬ e.IsDiag := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
  exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp hj).1.symm

private theorem mem_star_event {n : ℕ} (G : Graph n) (H : Finset (Fin n)) (i : Fin n) :
    G ∈ containsEdges (star H i) ↔ ∀ j ∈ H, i ≠ j → G.Adj i j := by
  constructor
  · intro h j hj hij
    exact h _ (Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, rfl⟩)
  · intro h e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
    exact h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm

theorem hasDegree_zero_constant {n : ℕ} {f : Score n} (hf : HasDegree 0 f)
    (G G' : Graph n) : f G = f G' := by
  funext i
  obtain ⟨P, hP, heval⟩ := hf i
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  rw [← heval G, ← heval G', hc]
  simp

private theorem geometric_bound (p : unitInterval) (hp : (p : ℝ) < 1) (m : ℕ) :
    (m : ℝ) * (p : ℝ) ^ (m-1) ≤ (1 - (p : ℝ))⁻¹ := by
  have hsum : (m : ℝ) * (p : ℝ)^(m-1) ≤ ∑ j ∈ Finset.range m, (p : ℝ)^j := by
    calc
      _ = ∑ _j ∈ Finset.range m, (p : ℝ)^(m-1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one p.2.1 p.2.2
        (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
  refine hsum.trans ?_
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hp), geom_sum_mul_neg]
  linarith [pow_nonneg p.2.1 m]

private theorem rounded_eq_sum_stars {n : ℕ} (G : Graph n) (y : Fin n → ℝ) :
    ((rounded G y).card : ℝ≥0∞) = ∑ i ∈ high y,
      (containsEdges (star (high y) i)).indicator (fun _ => (1 : ℝ≥0∞)) G := by
  classical
  simp only [Set.indicator_apply, mem_star_event]
  rw [← Finset.sum_filter]
  simp [rounded]

private theorem expected_rounded_card {n : ℕ} (p : unitInterval) (y : Fin n → ℝ) :
    ∫⁻ G, ((rounded G y).card : ℝ≥0∞) ∂(SimpleGraph.binomialRandom (Fin n) p) =
      ((high y).card : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) ^ ((high y).card - 1) := by
  classical
  simp_rw [rounded_eq_sum_stars]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (measurableSet_containsEdges _))]
  calc
    _ = ∑ i ∈ high y, (unitInterval.toNNReal p : ℝ≥0∞) ^ ((high y).card - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_indicator_const (measurableSet_containsEdges _) _, one_mul,
        prob_containsEdges p _ (star_offDiag _ _)]
      simp only [star, Finset.card_map, Finset.card_erase_of_mem hi]
    _ = _ := by simp

private theorem fixed_scores_probability {n : ℕ} (p : unitInterval) (hp : (p : ℝ) < 1)
    (y : Fin n → ℝ) (s : ℕ) (hs : 0 < s) (τ : ℝ) :
    SimpleGraph.binomialRandom (Fin n) p {G | success G y s τ} ≤
      ENNReal.ofReal ((1 - (p : ℝ))⁻¹ / (s : ℝ)) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let E : Set (Graph n) := {G | success G y s τ}
  have hE : MeasurableSet E := by
    let constScores : RandomScore n Unit := fun _ _ => y
    exact (measurableSet_success (f := constScores) (fun _ => measurable_const) s τ).preimage
      (measurable_id.prodMk (measurable_const (a := ())))
  have hle : (s : ℝ≥0∞) * μ E ≤
      ((high y).card : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) ^ ((high y).card-1) := calc
    _ = ∫⁻ G, E.indicator (fun _ => (s : ℝ≥0∞)) G ∂μ := (lintegral_indicator_const hE _).symm
    _ ≤ ∫⁻ G, ((rounded G y).card : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro G
      by_cases h : G ∈ E
      · simp only [Set.indicator_of_mem h]
        exact_mod_cast h.1
      · simp [Set.indicator_of_notMem h]
    _ = _ := expected_rounded_card p y
  have hfinite : ((high y).card : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) ^
      ((high y).card-1) ≠ ∞ := by finiteness
  have hr := ENNReal.toReal_mono hfinite hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.coe_toReal, unitInterval.coe_toNNReal] at hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ E)
    (div_nonneg (inv_nonneg.mpr (sub_nonneg.mpr p.2.2)) hs'.le)).mpr
  apply (le_div_iff₀ hs').mpr
  rw [mul_comm]
  exact hr.trans (geometric_bound p hp _)

/-- Degree zero allows arbitrary random scores that are independent of the graph.
The bound holds uniformly in the number of vertices, the seed law and the tolerance. -/
theorem degreeZero_success_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (hp : (p : ℝ) < 1) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : RandomScore n Ω) (hf : HasSeedDegree 0 f) (hm : ScoreMeasurable f)
    (s : ℕ) (hs : 0 < s) (τ : ℝ) :
    successProb p ν f s τ ≤ (1 - (p : ℝ))⁻¹ / (s : ℝ) := by
  classical
  let E : Set (Graph n × Ω) := {x | success x.1 (f x.1 x.2) s τ}
  let bound := (1 - (p : ℝ))⁻¹ / (s : ℝ)
  change ((jointLaw n p ν) E).toReal ≤ bound
  apply ENNReal.toReal_le_of_le_ofReal (div_nonneg (inv_nonneg.mpr (sub_nonneg.mpr p.2.2)) (Nat.cast_nonneg s))
  unfold jointLaw
  rw [Measure.prod_apply_symm (measurableSet_success hm s τ)]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal bound ∂ν := by
      apply lintegral_mono
      intro w
      have heq : (fun G : Graph n => (G, w)) ⁻¹' E = {G | success G (f ⊥ w) s τ} := by
        ext G
        change success G (f G w) s τ ↔ success G (f ⊥ w) s τ
        rw [show f G w = f ⊥ w from hasDegree_zero_constant (hf w) G ⊥]
      change SimpleGraph.binomialRandom (Fin n) p ((fun G : Graph n => (G, w)) ⁻¹' E) ≤ ENNReal.ofReal bound
      rw [heq]
      exact fixed_scores_probability p hp _ s hs τ
    _ = _ := by simp [bound]

end CliqueSearch
