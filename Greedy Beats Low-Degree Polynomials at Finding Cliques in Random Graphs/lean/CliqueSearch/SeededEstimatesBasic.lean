import CliqueSearch.RandomCubic
import Mathlib.MeasureTheory.Integral.Prod

/-! A feasible score can be modified on a null set of seeds so that every
graph receives a feasible vector. Each graph has positive mass for 0<p<1. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory BiasedCube
open scoped BigOperators

theorem ae_seed_all_graphs {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1)
    (P : Graph n → Ω → Prop) (h : ∀ᵐ x ∂jointLaw n p ν, P x.1 x.2) :
    ∀ᵐ w ∂ν, ∀ G, P G w := by
  classical
  rw [ae_all_iff]
  intro G
  have ha : ∀ᵐ G ∂SimpleGraph.binomialRandom (Fin n) p, ∀ᵐ w ∂ν, P G w := Measure.ae_ae_of_ae_prod h
  by_contra hg
  have hsub : ({G} : Set (Graph n)) ⊆ {H | ¬∀ᵐ w ∂ν, P H w} := by
    intro H hH
    rcases hH with rfl
    exact hg
  have hz := measure_mono_null hsub (ae_iff.mp ha)
  have hzr : (SimpleGraph.binomialRandom (Fin n) p).real {G} = 0 := by
    rw [measureReal_def,hz,ENNReal.toReal_zero]
  rw [graph_atom] at hzr
  have hpos : 0 < atom (p:ℝ) (graphBits G) := Finset.prod_pos fun i _ => by
    unfold weight
    split_ifs <;> linarith
  exact hpos.ne' hzr

def feasibleSeedScore {n m : ℕ} {Ω : Type*} (g : Graph n → Ω → Point n)
    (G : Graph n) (w : Ω) : Point n := by
  classical
  exact if g G w ∈ cappedHull G m then g G w else cliqueVector ∅

theorem feasibleSeedScore_mem {n m : ℕ} {Ω : Type*} (g : Graph n → Ω → Point n)
    (G : Graph n) (w : Ω) : feasibleSeedScore (m:=m) g G w ∈ cappedHull G m := by
  classical
  unfold feasibleSeedScore
  split_ifs with h
  · exact h
  · exact cliqueVector_mem (by simp) (by simp)

theorem measurable_feasibleSeedScore {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (g : Graph n → Ω → Point n) (G : Graph n) (hg : Measurable (g G)) :
    Measurable (feasibleSeedScore (m:=m) g G) := by
  classical
  have hs : IsClosed (cappedHull G m) := ((Set.toFinite _).image cliqueVector).isClosed_convexHull ℝ
  exact Measurable.ite (hg hs.measurableSet) hg measurable_const

theorem feasibleSeedScore_ae {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1)
    (g : Graph n → Ω → Point n) (hg : ∀ᵐ x ∂jointLaw n p ν, g x.1 x.2 ∈ cappedHull x.1 m) :
    ∀ᵐ w ∂ν, (fun G => feasibleSeedScore (m:=m) g G w) = (fun G => g G w) := by
  filter_upwards [ae_seed_all_graphs ν p hp h1 (fun G w => g G w ∈ cappedHull G m) hg] with w hw
  funext G
  simp [feasibleSeedScore,hw G]

theorem integrable_seed_offInfluence {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (p : unitInterval) (g : Graph n → Ω → Point n)
    (hg : ∀ G w, g G w ∈ cappedHull G m) (hm : ∀ G, Measurable (g G)) :
    Integrable (fun w => ∑ i, offCharge p (fun G => g G w) i) ν := by
  have hcoord (G : Graph n) (i : Fin n) : Measurable (fun w => g G w i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp (hm G)
  apply (integrable_vectorInfluence ν p g hg hm).mono'
  · unfold offCharge edgeInfluence mean delta
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 _ i)]
    exact off_influence_le_total p _

theorem integrable_seed_scoreMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (p : unitInterval) (b : ℝ) (g : Graph n → Ω → Point n)
    (hm : ∀ G, Measurable (g G)) : Integrable (fun w => ∑ i, scoreMass p b (fun G => g G w) i) ν := by
  unfold scoreMass mean
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro x _
  apply Integrable.const_mul
  have h := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp (hm (graphOfBits x))
  exact (integrable_const (1:ℝ)).indicator (measurableSet_le measurable_const h)

theorem integrable_seed_posteriorMass {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (p : unitInterval) (a : ℝ) (g : Graph n → Ω → Point n)
    (hm : ∀ G, Measurable (g G)) : Integrable (fun w => ∑ i, posteriorMass p a (fun G => g G w) i) ν := by
  unfold posteriorMass mean
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro x _
  apply Integrable.const_mul
  have hcoord (G : Graph n) (j : Fin n) : Measurable (fun w => g G w j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp (hm G)
  have hh : Measurable (fun w => revealed p (incidentEdges i) (fun y => g (graphOfBits y) w i) x) := by
    unfold revealed mean
    fun_prop
  have hi := (integrable_const (μ:=ν) (1:ℝ)).indicator (measurableSet_le (measurable_const (a:=a)) hh)
  exact hi.congr (ae_of_all _ fun w => by simp [event,posteriorEvent,bit,Set.indicator])

end CliqueSearch
