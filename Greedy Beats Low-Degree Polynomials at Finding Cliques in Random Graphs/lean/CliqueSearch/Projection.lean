import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-! The comparison of two projections used when deleting an edge.
The second feasible set is smaller; one comparison point has to be corrected. -/
namespace CliqueSearch
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The corrected comparison point is `x₀ - w`. In the clique application
`w` is the mass of cliques containing both endpoints times a unit vector. -/
theorem projection_move {K₀ K₁ : Set E} (hK₀ : Convex ℝ K₀) (hK₁ : Convex ℝ K₁)
    {v₀ v₁ x₀ x₁ w : E} {r : ℝ} (hx₀ : x₀ ∈ K₀) (hx₁ : x₁ ∈ K₁)
    (hsub : K₁ ⊆ K₀) (hcorrect : x₀ - w ∈ K₁)
    (hmin₀ : ‖v₀ - x₀‖ = ⨅ x : K₀, ‖v₀ - (x : E)‖)
    (hmin₁ : ‖v₁ - x₁‖ = ⨅ x : K₁, ‖v₁ - (x : E)‖)
    (hw : inner ℝ (v₁ - x₁) w ≤ r) :
    ‖x₀ - x₁‖ ^ 2 ≤ ‖v₀ - v₁‖ ^ 2 + 2 * r := by
  have h₀ := (norm_eq_iInf_iff_real_inner_le_zero hK₀ hx₀).mp hmin₀ x₁ (hsub hx₁)
  have h₁ := (norm_eq_iInf_iff_real_inner_le_zero hK₁ hx₁).mp hmin₁ (x₀ - w) hcorrect
  have hshift : x₀ - w - x₁ = (x₀ - x₁) - w := sub_right_comm _ _ _
  rw [hshift, inner_sub_right] at h₁
  rw [show x₁ - x₀ = -(x₀ - x₁) by abel, inner_neg_right] at h₀
  have hstep : ‖x₀ - x₁‖^2 ≤ inner ℝ (v₀ - v₁) (x₀ - x₁) + r := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at h₀ h₁ hw ⊢
    linarith
  have hcs := real_inner_le_norm (v₀ - v₁) (x₀ - x₁)
  nlinarith [sq_nonneg (‖v₀ - v₁‖ - ‖x₀ - x₁‖)]

end CliqueSearch
