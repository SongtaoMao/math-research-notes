import CliqueSearch.AmplificationWeight
import CliqueSearch.AmplificationDetector
import CliqueSearch.AmplificationBlend

/-! The single-edge sensitivity estimate before summing over graph edges. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

private theorem blend_continuous_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pre : List (ℝ × E)) : Continuous (blendBlocks pre) := by
  induction pre with
  | nil => exact continuous_id
  | cons z l ih => exact continuous_const.add (continuous_const.smul ih)

/-- Uniform-seed perturbation estimate. The two detector values and vector
values refer to the two states of a *single* edge; all other block vectors,
weights, and uniform seeds stay fixed. -/
theorem amplified_edge_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pre : List (ℝ × E)) (hpre : ∀ z ∈ pre, z.1 ∈ Set.Icc (0:ℝ) 1)
    (x x' y : E) {a b R r : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) (hR : dist x' y ^2 ≤ R)
    (hd : |a-b| ≤ dist x x' / r) :
    let F := fun a (x : E) u => blendBlocks pre (blendBlock (amplificationWeight a u) x y)
    (∫ u in (0:ℝ)..1, dist (F a x u) (F b x' u)^2) ≤
      (2 + 8*R/(3*r^2)) * dist x x'^2 := by
  let F := fun a (x : E) u => blendBlocks pre (blendBlock (amplificationWeight a u) x y)
  let diff := fun u => (amplificationWeight a u - amplificationWeight b u)^2
  have hdiff : Continuous diff := ((amplificationWeight_continuous a).sub
    (amplificationWeight_continuous b)).pow 2
  have hc (c : ℝ) (v : E) : Continuous (F c v) := by
    apply (blend_continuous_tail pre).comp
    exact ((amplificationWeight_continuous c).smul continuous_const).add
      ((continuous_const.sub (amplificationWeight_continuous c)).smul continuous_const)
  have hi := ((hc a x).dist (hc b x')).pow 2
  have right : Continuous (fun u => 2*dist x x'^2 + (2*R)*diff u) :=
    continuous_const.add (continuous_const.mul hdiff)
  have hR0 : 0 ≤ R := (sq_nonneg _).trans hR
  have hcoef : (a-b)^2 ≤ (dist x x'/r)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  change (∫ u in (0:ℝ)..1, dist (F a x u) (F b x' u)^2) ≤ _
  calc
    _ ≤ ∫ u in (0:ℝ)..1, 2*dist x x'^2 + (2*R)*diff u := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hi.intervalIntegrable 0 1)
        (right.intervalIntegrable 0 1)
      intro u hu
      have hp := pow_le_pow_left₀ dist_nonneg (blendBlocks_prefix_dist pre hpre
        (blendBlock (amplificationWeight a u) x y)
        (blendBlock (amplificationWeight b u) x' y)) 2
      apply hp.trans
      dsimp [diff]
      calc
        _ ≤ _ := blendBlock_sq_dist x x' y (t':=amplificationWeight b u)
          (amplificationWeight_mem_Icc (a:=a) hu.1) hR
        _ = _ := by ring
    _ = 2*dist x x'^2 + (2*R)*(∫ u in (0:ℝ)..1, diff u) := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => 2*dist x x'^2)
        (g := fun u : ℝ => (2*R)*diff u) intervalIntegrable_const
        (show IntervalIntegrable (fun u : ℝ => (2*R)*diff u) volume 0 1 from
          (continuous_const.mul hdiff).intervalIntegrable 0 1),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp
    _ ≤ 2*dist x x'^2 + (2*R)*((4/3)*(dist x x'/r)^2) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (amplificationWeight_mean_sq_le ha hb).trans (mul_le_mul_of_nonneg_left hcoef (by norm_num))
    _ = _ := by field_simp; ring

end CliqueSearch
