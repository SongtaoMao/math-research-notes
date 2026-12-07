import CliqueSearch.AmplificationGraph
import CliqueSearch.ProjectionEnergy

/-! Restricting a graph to a block commutes with setting an edge bit, and the
restriction preserves the product graph law. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch
open BiasedCube

def amplificationBits {B n : ℕ} (x : Edge (B*n) → Bool) (j : Fin B) (e : Edge n) :=
  x (blockEdge (amplificationVertices B n) (j,e))

theorem amplificationBlock_graphOfBits {B n : ℕ} (x : Edge (B*n) → Bool) (j : Fin B) :
    blockGraph (amplificationVertices B n) (graphOfBits x) j =
      graphOfBits (amplificationBits x j) := by
  unfold blockGraph
  rw [show graphBits (graphOfBits x) = x from (graphCubeEquiv _).right_inv x]
  rfl

theorem amplificationBits_update_self {B n : ℕ} (x : Edge (B*n) → Bool) (j : Fin B)
    (e : Edge n) (v : Bool) :
    amplificationBits (Function.update x (blockEdge (amplificationVertices B n) (j,e)) v) j =
      Function.update (amplificationBits x j) e v := by
  funext f
  by_cases h : f = e
  · subst f; simp [amplificationBits]
  · have h' := (blockEdge (amplificationVertices B n)).injective.ne
        (show (j,f) ≠ (j,e) by simp [h])
    simp [amplificationBits,Function.update_of_ne,h,h']

theorem amplificationBits_update_other {B n : ℕ} (x : Edge (B*n) → Bool) (j : Fin B)
    (e : Edge (B*n)) (v : Bool) (he : ∀ f, blockEdge (amplificationVertices B n) (j,f) ≠ e) :
    amplificationBits (Function.update x e v) j = amplificationBits x j := by
  funext f
  exact Function.update_of_ne (he f) _ _

theorem mean_amplificationBits {B n : ℕ} (p : unitInterval) (j : Fin B)
    (f : (Edge n → Bool) → ℝ) :
    mean (p:ℝ) (fun x => f (amplificationBits x j)) = mean (p:ℝ) f := by
  let J := amplificationVertices B n
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let F := fun G : Graph n => f (graphBits G)
  have hp := (measurePreserving_eval (fun _ : Fin B => μ) j).comp (blockGraphs_law J p)
  have hmap : ∫ G, F (blockGraph J G j) ∂SimpleGraph.binomialRandom (Fin (B*n)) p =
      ∫ G, F G ∂μ := by
    rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable (measurable_of_finite F).aestronglyMeasurable).symm
  have b : ∀ {k : ℕ} (x : Edge k → Bool), graphBits (graphOfBits x) = x :=
    fun x => (graphCubeEquiv _).right_inv x
  dsimp only [μ,F,J] at hmap
  rw [integral_eq_cube_mean,integral_eq_cube_mean] at hmap
  simpa only [amplificationBlock_graphOfBits,b] using hmap

/-- Every nonzero term comes from an internal edge, with no multiplicities. -/
theorem amplification_sum_edges {B n : ℕ} (v : Edge (B*n) → ℝ)
    (cross : ∀ e, e ∉ Set.range (blockEdge (amplificationVertices B n)) → v e = 0) :
    ∑ e, v e = ∑ b : Fin B, ∑ e : Edge n, v (blockEdge (amplificationVertices B n) (b,e)) := by
  let J := blockEdge (amplificationVertices B n)
  have h := Finset.sum_subset (s₁:=Finset.univ.map J) (s₂:=Finset.univ) (Finset.subset_univ _)
    (fun e _ he => cross e (fun ⟨z,hz⟩ => he (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,hz⟩)))
  rw [←h,Finset.sum_map,Fintype.sum_prod_type]

end CliqueSearch
