import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic

/-! Zero-padding a block vector into the ambient Euclidean vertex space. -/
noncomputable section
open scoped BigOperators
namespace CliqueSearch

def embedAmplificationBlock {B n : ℕ} (b : Fin B) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (B*n)) where
  toFun x := WithLp.toLp 2 fun i =>
    let u := finProdFinEquiv.symm i
    if u.1 = b then x u.2 else 0
  map_add' x y := by
    ext i
    by_cases h : i.divNat = b <;> simp [h,PiLp.add_apply]
  map_smul' t x := by
    ext i
    by_cases h : i.divNat = b <;> simp [h,PiLp.smul_apply]

@[simp] theorem embedAmplificationBlock_coord {n B : ℕ} (b j : Fin B) (v : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    embedAmplificationBlock b x (finProdFinEquiv (j,v)) = if j = b then x v else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (j,v))).1 = b then
    x (finProdFinEquiv.symm (finProdFinEquiv (j,v))).2 else 0) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem embedAmplificationBlock_norm {n B : ℕ} (j : Fin B) (x : EuclideanSpace ℝ (Fin n)) :
    ‖embedAmplificationBlock j x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (B*n) => (embedAmplificationBlock j x i)^2),
    Fintype.sum_prod_type]
  simp

@[simp] theorem embedAmplificationBlock_dist {n B : ℕ} (j : Fin B)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (embedAmplificationBlock j x) (embedAmplificationBlock j y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, embedAmplificationBlock_norm, dist_eq_norm]

end CliqueSearch
