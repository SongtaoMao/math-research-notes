import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The nested convex combination of independent block vectors, with estimates
when one graph edge changes the vector and its coefficient in a single block. -/
noncomputable section
namespace CliqueSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blendBlock (t : ℝ) (x y : E) := t • x + (1-t) • y

def blendBlocks (blocks : List (ℝ × E)) (tail : E) : E :=
  blocks.foldr (fun block y => blendBlock block.1 block.2 y) tail

theorem blendBlocks_mem {K : Set E} (hK : Convex ℝ K) {tail : E} (h : tail ∈ K)
    (blocks : List (ℝ × E)) (valid : ∀ z ∈ blocks, z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.2 ∈ K) :
    blendBlocks blocks tail ∈ K := by
  induction blocks with
  | nil => exact h
  | cons z zs ih =>
    obtain ⟨ht,hx⟩ := valid z (List.mem_cons_self ..)
    exact hK hx (ih (fun v hv => valid v (List.mem_cons_of_mem z hv))) ht.1
      (sub_nonneg.mpr ht.2) (by ring)

theorem blendBlocks_norm_le {R : ℝ} {tail : E} (h : ‖tail‖ ≤ R)
    (blocks : List (ℝ × E)) (valid : ∀ z ∈ blocks, z.1 ∈ Set.Icc (0:ℝ) 1 ∧ ‖z.2‖ ≤ R) :
    ‖blendBlocks blocks tail‖ ≤ R := by
  have mem : blendBlocks blocks tail ∈ Metric.closedBall 0 R := by
    apply blendBlocks_mem (convex_closedBall (0:E) R) (by simpa using h) blocks
    intro z hz
    simpa using valid z hz
  simpa using mem

/-- Earlier blocks cannot increase the size of an edge perturbation. -/
theorem blendBlocks_prefix_dist (blocks : List (ℝ × E))
    (valid : ∀ z ∈ blocks, z.1 ∈ Set.Icc (0:ℝ) 1) (u v : E) :
    dist (blendBlocks blocks u) (blendBlocks blocks v) ≤ dist u v := by
  induction blocks with
  | nil => rfl
  | cons z zs ih =>
    have ht := valid z (List.mem_cons_self ..)
    have h := ih (fun v hv => valid v (List.mem_cons_of_mem z hv))
    change dist (z.1 • z.2 + (1-z.1) • _) (z.1 • z.2 + (1-z.1) • _) ≤ _
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])).trans h

/-- The perturbation inside a block consists of the change of its vector and
the change of its mixing weight against the unchanged tail. -/
theorem blendBlock_sq_dist (x x' y : E) {t t' R : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : dist x' y ^ 2 ≤ R) :
    dist (blendBlock t x y) (blendBlock t' x' y)^2 ≤
      2 * dist x x'^2 + 2 * (t-t')^2 * R := by
  have eq : blendBlock t x y - blendBlock t' x' y =
      t • (x-x') + (t-t') • (x'-y) := by
    simp only [blendBlock, smul_sub, sub_smul, one_smul]
    abel
  have hn : dist (blendBlock t x y) (blendBlock t' x' y) ≤
      dist x x' + |t-t'| *dist x' y := by
    rw [dist_eq_norm, eq]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1, ← dist_eq_norm]
    rw [Real.dist_eq]
    exact add_le_add (mul_le_of_le_one_left (dist_nonneg (x:=x) (y:=x')) ht.2) le_rfl
  have hr := mul_le_mul_of_nonneg_left hd (sq_nonneg (t-t'))
  have hs := pow_le_pow_left₀ dist_nonneg hn 2
  have hs' := sq_nonneg (dist x x' - |t-t'| *dist x' y)
  have hab : |t-t'|^2 = (t-t')^2 := sq_abs _
  nlinarith [congrArg (fun a => a * dist x' y ^2) hab]

end CliqueSearch
