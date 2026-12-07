import CliqueSearch.HypergraphMoments
import CliqueSearch.HypergraphUniformSelector
import CliqueSearch.BlockLaw

/-! Independent block samples inside the full uniform hypergraph. -/
noncomputable section
namespace CliqueSearch.Hypergraph.Uniform
open CliqueSearch.Hypergraph MeasureTheory ProbabilityTheory Classical
open scoped BigOperators

def blockEdge {n B m : ℕ} (j : ℕ) (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) :
    Fin B × UniformEdge (Fin m) j ↪ UniformEdge (Fin n) j where
  toFun z := ⟨z.2.val.map (blockVertex J z.1), by rw [Finset.card_map,z.2.property]⟩
  inj' := by
    rintro ⟨b,⟨e,he⟩⟩ ⟨c,⟨f,hf⟩⟩ h
    have hx := congrArg Subtype.val h
    change e.map (blockVertex J b) = f.map (blockVertex J c) at hx
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hb : b = c := by
      have hm : blockVertex J b i ∈ f.map (blockVertex J c) := hx ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hm
      exact (Prod.mk.inj (J.injective hk)).1.symm
    subst c
    have hef := Finset.map_injective (blockVertex J b) hx
    subst f;rfl

def blockGraph {n B m : ℕ} {j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n)
    (g : UniformGraph j n) (b : Fin B) : UniformGraph j m := fun e => g (blockEdge j hj J (b,e))

theorem blockGraphs_law {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (p : unitInterval) :
    MeasurePreserving (blockGraph hj J) (vacantLaw j n p)
      (Measure.pi fun _ : Fin B => vacantLaw j m p) :=
  CliqueSearch.restrict_bits (blockEdge j hj J) (bernoulliMeasure true false (unitInterval.symm p))

abbrev jointLaw (j n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (ν : Measure Ω) :=
  (vacantLaw j n p).prod ν

def blockSamples {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n)
    (ω : UniformGraph j n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) := (blockGraph hj J ω.1 b, ω.2 b)

theorem blockSamples_law {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    MeasurePreserving (blockSamples hj J) (jointLaw j n p (blockSeedLaw B m s ρ))
      (Measure.pi fun _ : Fin B => sampleLaw j p ρ (Finset.univ.powersetCard s : Finset (Finset (Fin m)))) := by
  let g := vacantLaw j m p
  let c := blockCoins m s ρ
  exact (measurePreserving_arrowProdEquivProdArrow (UniformGraph j m) (Set (Finset (Fin m))) (Fin B)
    (fun _ => g) (fun _ => c)).symm.comp
    ((blockGraphs_law hj J p).prod (MeasurePreserving.id (blockSeedLaw B m s ρ)))

def localCount (j m s : ℕ) (ω : UniformGraph j m × Set (Finset (Fin m))) : ℕ :=
  (retained j (Finset.univ.powersetCard s) ω).card

def countLaw (j m s : ℕ) (p ρ : unitInterval) :=
  (sampleLaw j p ρ (Finset.univ.powersetCard s)).map (localCount j m s)

instance {j m s : ℕ} (p ρ : unitInterval) : IsProbabilityMeasure (countLaw j m s p ρ) := by
  unfold countLaw sampleLaw
  exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

def blockCounts {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : UniformGraph j n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) := localCount j m s (blockSamples hj J ω b)

theorem blockCounts_law {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    MeasurePreserving (blockCounts hj J s) (jointLaw j n p (blockSeedLaw B m s ρ))
      (Measure.pi fun _ : Fin B => countLaw j m s p ρ) :=
  (measurePreserving_pi _ _ (fun _ : Fin B => (show MeasurePreserving (localCount j m s)
    (sampleLaw j p ρ (Finset.univ.powersetCard s)) (countLaw j m s p ρ) from ⟨.of_discrete,rfl⟩))).comp
    (blockSamples_law hj J p ρ s)

theorem blockCount_law {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) (b : Fin B) :
    MeasurePreserving (fun ω => blockCounts hj J s ω b) (jointLaw j n p (blockSeedLaw B m s ρ)) (countLaw j m s p ρ) :=
  (measurePreserving_eval _ b).comp (blockCounts_law hj J p ρ s)

theorem blockCounts_independent {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    iIndepFun (fun b ω => blockCounts hj J s ω b) (jointLaw j n p (blockSeedLaw B m s ρ)) := by
  have : IsProbabilityMeasure (jointLaw j n p (blockSeedLaw B m s ρ)) := by unfold jointLaw; infer_instance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => Measurable.of_discrete.aemeasurable)]
  simpa only [(blockCount_law hj J p ρ s _).map_eq] using (blockCounts_law hj J p ρ s).map_eq

theorem block_independent_iff {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n)
    (G : UniformGraph j n) (b : Fin B) (S : Finset (Fin m)) :
    G ∈ absentOn (inducedEdges (S.map (blockVertex J b)) j) ↔
    blockGraph hj J G b ∈ absentOn (inducedEdges S j) := by
  classical
  constructor
  · intro h e he
    apply h
    exact mem_inducedEdges.mpr (Finset.map_subset_map.mpr (mem_inducedEdges.mp he))
  · intro h e he
    have hs : e.val ⊆ S.map (blockVertex J b) := mem_inducedEdges.mp he
    let T := S.filter fun v => blockVertex J b v ∈ e.val
    have heq : T.map (blockVertex J b) = e.val := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hu).2
      · intro hv
        obtain ⟨u,hu,hv'⟩ := Finset.mem_map.mp (hs hv)
        exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hv' ▸ hv⟩,hv'⟩
    let e' : UniformEdge (Fin m) j := ⟨T, by rw [← Finset.card_map (blockVertex J b),heq,e.property]⟩
    have hx : blockEdge j hj J (b,e') = e := Subtype.ext heq
    rw [← hx]
    exact h e' (mem_inducedEdges.mpr (Finset.filter_subset _ _))

theorem counted_blockCandidates {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : UniformGraph j n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) :
    counted ω.1 (blockCandidates J s ω.2 b) =
      (retained j (Finset.univ.powersetCard s) (blockSamples hj J ω b)).map
        (Finset.mapEmbedding (blockVertex J b)).toEmbedding := by
  classical
  unfold blockCandidates counted retained blockSamples
  rw [Finset.filter_map]
  simp [Finset.filter_filter,block_independent_iff hj J]

theorem count_eq_blockCounts {n B m j : ℕ} (hj : 0 < j) (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : UniformGraph j n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) :
    (counted ω.1 (blockCandidates J s ω.2 b)).card = blockCounts hj J s ω b := by
  rw [counted_blockCandidates hj,Finset.card_map]; rfl

end CliqueSearch.Hypergraph.Uniform
