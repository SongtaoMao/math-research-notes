import CliqueSearch.AmplificationMass
import CliqueSearch.AmplificationUniform

/-! Transfer the i.i.d. expected count to the actual larger graph and its
independent uniform seed vector. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

theorem amplification_graph_coord_continuous {B n : ℕ} (g : Graph n → Point n)
    (α : Graph n → unitInterval) (G : Graph (B*n)) (v : Fin (B*n)) :
    Continuous (fun u : Fin B → unitInterval => amplificationScore g α
      (fun j => (blockGraph (amplificationVertices B n) G j,u j)) v) :=
  (PiLp.continuous_apply 2 (fun _ : Fin (B*n) => ℝ) v).comp
    (amplificationUniform_continuous
      (fun j => g (blockGraph (amplificationVertices B n) G j))
      (fun j => α (blockGraph (amplificationVertices B n) G j)))

theorem amplification_graph_expected_count {B n : ℕ} (p : unitInterval) (g : Graph n → Point n)
    (α : Graph n → unitInterval) {β t m : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hα : ∀ z, 0 < (α z : ℝ) → m ≤ ((Finset.univ.filter fun v => β < g z v).card : ℝ))
    (hB : 1 ≤ (B : ℝ) * ∫ z, (α z : ℝ)^2 ∂SimpleGraph.binomialRandom (Fin n) p) :
    m*((1-t)/2) ≤ ∫ u : Fin B → unitInterval, ∫ G,
      ((above (t*β) (amplificationScore g α
        (fun j => (blockGraph (amplificationVertices B n) G j,u j)))).card : ℝ)
          ∂SimpleGraph.binomialRandom (Fin (B*n)) p
          ∂Measure.pi (fun _ : Fin B => (volume : Measure unitInterval)) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let Q := Measure.pi (fun _ : Fin B => μ.prod (volume : Measure unitInterval))
  let count := fun z : Fin B → Graph n × unitInterval => ((above (t*β) (amplificationScore g α z)).card : ℝ)
  let J := amplificationVertices B n
  let samples := fun z : Graph (B*n) × (Fin B → unitInterval) => fun j => (blockGraph J z.1 j,z.2 j)
  have hp : MeasurePreserving samples (jointLaw (B*n) p
      (Measure.pi (fun _ : Fin B => (volume : Measure unitInterval)))) Q := amplificationBlockSamples_law p
  have hi : Integrable count Q := above_count_integrable Q _ _ (amplificationScore_coord_measurable g α)
  apply (amplification_expected_count μ g α ht hβ hm hα hB).trans_eq
  calc
    ∫ z, count z ∂Q = ∫ z, count (samples z) ∂jointLaw (B*n) p
        (Measure.pi (fun _ : Fin B => (volume : Measure unitInterval))) := by
      rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    _ = _ := integral_prod_symm _ (hp.integrable_comp_of_integrable hi)

end CliqueSearch
