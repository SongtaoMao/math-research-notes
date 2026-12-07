import CliqueSearch.AmplificationVariation

/-! Mean squared perturbation under the product of uniform seeds. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

def amplificationUniform {B n : ℕ} (x : Fin B → EuclideanSpace ℝ (Fin n))
    (a : Fin B → unitInterval) (u : Fin B → unitInterval) :=
  amplificationOutput (fun j => amplificationWeight (a j) (u j)) x

private theorem blend_continuous_weights {S E : Type*} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℕ} (w : Fin B → S → ℝ) (x : Fin B → E)
    (hw : ∀ j, Continuous (w j)) : Continuous (fun u =>
        blendBlocks (List.ofFn fun j => (w j u,x j)) 0) := by
  induction B with
  | zero => exact continuous_const
  | succ B ih =>
    simp only [List.ofFn_succ]
    exact ((hw 0).smul continuous_const).add ((continuous_const.sub (hw 0)).smul
      (ih (fun j => w j.succ) (fun j => x j.succ) (fun j => hw j.succ)))

theorem amplificationUniform_continuous {B n : ℕ} (x : Fin B → EuclideanSpace ℝ (Fin n))
    (a : Fin B → unitInterval) : Continuous (amplificationUniform x a) :=
  blend_continuous_weights _ _ (fun j => (amplificationWeight_continuous _).comp
    (continuous_subtype_val.comp (continuous_apply j)))

theorem amplificationUniform_variation {B n : ℕ} (x x' : Fin B → EuclideanSpace ℝ (Fin n))
    (a a' : Fin B → unitInterval) (b : Fin B) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hx : ∀ j, ‖x' j‖ ≤ L) (hz : ∀ j, j ≠ b → a j = a' j ∧ x j = x' j)
    (hd : |(a b:ℝ)-a' b| ≤ dist (x b) (x' b)/r) :
    (∫ u, dist (amplificationUniform x a u) (amplificationUniform x' a' u)^2
        ∂Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))) ≤
      (2+8*(2*L)^2/(3*r^2))*dist (x b) (x' b)^2 := by
  let μ := Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))
  let diff := fun u : unitInterval => (amplificationWeight (a b) u-amplificationWeight (a' b) u)^2
  let d := dist (x b) (x' b)
  have hdiff : Continuous diff := (((amplificationWeight_continuous _).sub
    (amplificationWeight_continuous _)).pow 2).comp continuous_subtype_val
  have deval : Continuous (fun u : Fin B → unitInterval => diff (u b)) :=
    hdiff.comp (continuous_apply b)
  have hI := ((amplificationUniform_continuous x a).dist
    (amplificationUniform_continuous x' a')).pow 2
  have hre : Continuous (fun u : Fin B → unitInterval => 2*d^2+2*(2*L)^2*diff (u b)) :=
    continuous_const.add (continuous_const.mul deval)
  have proj := measurePreserving_eval (fun _ : Fin B => (volume : Measure unitInterval)) b
  have hmap : ∫ u : Fin B → unitInterval, diff (u b) ∂μ = ∫ v, diff v := by
    rw [← proj.map_eq]
    exact (integral_map proj.measurable.aemeasurable hdiff.aestronglyMeasurable).symm
  have hcoef : ((a b:ℝ)-a' b)^2 ≤ (d/r)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  calc
    _ ≤ ∫ u : Fin B → unitInterval, 2*d^2+2*(2*L)^2*diff (u b) ∂μ := by
      apply integral_mono (hI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hre.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro u
      exact (amplificationOutput_one_changed_block _ _ x x' b hL
        (fun j => amplificationWeight_mem_Icc (u j).2.1) hx
        (fun j hj => ⟨by rw [(hz j hj).1],(hz j hj).2⟩)).trans_eq (by dsimp [d,diff]; ring)
    _ = 2*d^2 + 2*(2*L)^2 * ∫ v, diff v := by
      rw [integral_add (f:=fun _ => 2*d^2) (g:=fun u : Fin B → unitInterval => 2*(2*L)^2*diff (u b))
        (integrable_const _) ((continuous_const.mul deval).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),integral_const,integral_const_mul,hmap]
      simp
    _ ≤ 2*d^2 + 2*(2*L)^2 * ((4/3)*(d/r)^2) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left ((amplificationWeight_uniform_variation (a b) (a' b)).trans
        (mul_le_mul_of_nonneg_left hcoef (by norm_num))) (by positivity)
    _ = _ := by dsimp [d]; field_simp; ring

end CliqueSearch
