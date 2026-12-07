import CliqueSearch.AmplificationOutput
import CliqueSearch.CliqueHull
import CliqueSearch.BlockLaw
import CliqueSearch.AmplificationProbability

/-! The amplified vector lies in the clique hull of the actual larger graph,
including when edges between different blocks are arbitrary. -/
noncomputable section
open MeasureTheory
namespace CliqueSearch

def amplificationVertices (B n : ℕ) : Fin B × Fin n ↪ Fin (B*n) :=
  finProdFinEquiv.toEmbedding

private theorem embedAmplificationBlock_cliqueVector {B n : ℕ} (j : Fin B) (S : Finset (Fin n)) :
    embedAmplificationBlock j (cliqueVector S) =
      cliqueVector (S.map (blockVertex (amplificationVertices B n) j)) := by
  ext i
  obtain ⟨⟨b,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [embedAmplificationBlock_coord]
  have h : finProdFinEquiv (b,v) ∈ S.map (blockVertex (amplificationVertices B n) j) ↔
      b = j ∧ v ∈ S := by
    constructor
    · intro h
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp h
      change finProdFinEquiv (j,u) = finProdFinEquiv (b,v) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
      exact ⟨rfl,hu⟩
    · rintro ⟨rfl,hv⟩; exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
  change (if b = j then (if v ∈ S then (1:ℝ) else 0) else 0) =
    (if _ then 1 else 0)
  simp only [h]
  split_ifs <;> simp_all

theorem embedAmplificationBlock_mem {B n m : ℕ} (G : Graph (B*n)) (b : Fin B) {x : Point n}
    (hx : x ∈ cappedHull (blockGraph (amplificationVertices B n) G b) m) :
    embedAmplificationBlock b x ∈ cappedHull G m := by
  apply (convexHull_min (t := (embedAmplificationBlock b) ⁻¹' cappedHull G m) ?_
    ((convex_convexHull ℝ _).linear_preimage _)) hx
  rintro _ ⟨S,⟨hS,hm⟩,rfl⟩
  change embedAmplificationBlock b (cliqueVector S) ∈ cappedHull G m
  rw [embedAmplificationBlock_cliqueVector]
  exact cliqueVector_mem ((block_clique_iff _ _ _ _).2 hS) (by simpa using hm)

theorem amplificationOutput_mem {B n m : ℕ} (G : Graph (B*n)) (w : Fin B → ℝ)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (x : Fin B → Point n)
    (hx : ∀ j, x j ∈ cappedHull (blockGraph (amplificationVertices B n) G j) m) :
    amplificationOutput w x ∈ cappedHull G m := by
  unfold amplificationOutput
  refine blendBlocks_mem (convex_convexHull ℝ _) ?_ _ ?_
  · have hz : cliqueVector (∅ : Finset (Fin (B*n))) = 0 := by ext i; simp [cliqueVector]
    rw [← hz]; exact cliqueVector_mem (by simp) (by simp)
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨hw j,embedAmplificationBlock_mem G j (hx j)⟩

theorem amplificationBlockSamples_law {B n : ℕ} (p : unitInterval) :
    MeasurePreserving
      (fun z : Graph (B*n) × (Fin B → unitInterval) => fun j =>
        (blockGraph (amplificationVertices B n) z.1 j, z.2 j))
      (jointLaw (B*n) p (Measure.pi fun _ : Fin B => (volume : Measure unitInterval)))
      (Measure.pi fun _ : Fin B =>
        (SimpleGraph.binomialRandom (Fin n) p).prod (volume : Measure unitInterval)) :=
  (measurePreserving_arrowProdEquivProdArrow (Graph n) unitInterval (Fin B)
    (fun _ => SimpleGraph.binomialRandom (Fin n) p) (fun _ => (volume : Measure unitInterval))).symm.comp
    ((blockGraphs_law (amplificationVertices B n) p).prod (MeasurePreserving.id _))

end CliqueSearch
