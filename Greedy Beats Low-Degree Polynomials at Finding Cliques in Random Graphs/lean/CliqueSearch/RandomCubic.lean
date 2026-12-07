import CliqueSearch.AmplifiedCubic
import CliqueSearch.GraphCubic
import CliqueSearch.ProjectionEnergy

/-! Cubic estimate on the expected high-coordinate count with independent random seeds. -/
noncomputable section
namespace CliqueSearch
open BiasedCube MeasureTheory
open scoped BigOperators

theorem integral_above_eq_mass {n : ℕ} (p : unitInterval) (b : ℝ) (g : Graph n → Point n) :
    (∫ G, ((above b (g G)).card : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∑ i, scoreMass (p:ℝ) b g i := by
  rw [integral_eq_cube_mean]
  have per (G : Graph n) : ((above b (g G)).card : ℝ) =
      ∑ i : Fin n, if b ≤ g G i then (1:ℝ) else 0 := by simp [above, Finset.sum_boole]
  simp_rw [per, expect_finsum]
  rfl

theorem off_influence_le_total {n : ℕ} (p : unitInterval) (g : Graph n → Point n) :
    ∑ i, offCharge (p:ℝ) g i ≤ vectorInfluence (p:ℝ) g := by
  rw [vectorInfluence_coordinates]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
  intro e _ _
  have h := expect_le p.2.1 p.2.2 (fun x => sq_nonneg (delta e (fun y => g (graphOfBits y) i) x))
  rw [mean_constant] at h
  exact mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) h

theorem vectorInfluence_nonnegative {n : ℕ} (p : unitInterval) (g : Graph n → Point n) :
    0 ≤ vectorInfluence (p:ℝ) g :=
  (Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 g i).trans (off_influence_le_total p g)

theorem integrable_vectorInfluence_of_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (p : unitInterval) (g : Graph n → Ω → Point n)
    {R : ℝ} (hg : ∀ G w, ‖g G w‖ ≤ R) (hmeas : ∀ G, Measurable (g G)) :
    Integrable (fun w => vectorInfluence p (fun G => g G w)) ν := by
  unfold vectorInfluence mean
  apply integrable_finsetSum
  intro e _
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro x _
  apply Integrable.const_mul
  let G := graphOfBits (Function.update x e true)
  let H := graphOfBits (Function.update x e false)
  apply Integrable.of_bound (((hmeas G).sub (hmeas H)).norm.pow_const 2).aestronglyMeasurable
    ((2*R)^2)
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have h := norm_sub_le (g G w) (g H w)
  change ‖g G w - g H w‖ ≤ 2*R
  linarith [hg G w,hg H w]

theorem integrable_vectorInfluence {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (p : unitInterval) (g : Graph n → Ω → Point n)
    (hg : ∀ G w, g G w ∈ cappedHull G m) (hmeas : ∀ G, Measurable (g G)) :
    Integrable (fun w => vectorInfluence p (fun G => g G w)) ν := by
  apply integrable_vectorInfluence_of_bound ν p g (R:=Real.sqrt m) _ hmeas
  intro G w
  exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr (cappedHull_norm_sq_le (hg G w))

theorem random_cubic_bound {n m : ℕ} (p : unitInterval) {b C : ℝ} (hC : 0 ≤ C)
    (cubic : ∀ (n m : ℕ) (v : Graph n → Point n), (∀ G, v G ∈ cappedHull G m) →
       ∑ i, scoreMass p b v i ≤ C*(1+∑ i, offCharge p v i)^(1/3:ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (g : Graph n → Ω → Point n) (hg : ∀ G w, g G w ∈ cappedHull G m)
    (hmeas : ∀ G, Measurable (g G)) :
    (∫ w, ∫ G, ((above b (g G w)).card : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p ∂ν) ≤
      C*(1+∫ w, vectorInfluence p (fun G => g G w) ∂ν)^(1/3:ℝ) := by
  simp_rw [integral_above_eq_mass]
  apply average_cubic_bound ν hC
  · unfold scoreMass mean
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro x _
    apply Integrable.const_mul
    have hcoord : Measurable (fun w => g (graphOfBits x) w i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp (hmeas _)
    have hset := measurableSet_le (measurable_const (a := b)) hcoord
    exact (integrable_const (1:ℝ)).indicator hset
  · exact integrable_vectorInfluence ν p g hg hmeas
  · exact fun w => vectorInfluence_nonnegative p _
  · intro w
    apply (cubic n m _ (fun G => hg G w)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    have hn : 0 ≤ ∑ i, offCharge p (fun G => g G w) i :=
      Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 _ i
    exact Real.rpow_le_rpow (by linarith) (add_le_add_right (off_influence_le_total p _) 1)
      (by norm_num)

end CliqueSearch
