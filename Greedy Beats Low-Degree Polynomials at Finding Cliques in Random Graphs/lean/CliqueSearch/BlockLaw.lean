import CliqueSearch.GraphCube
import CliqueSearch.Moments
import CliqueSearch.Upper
import Mathlib.Probability.Independence.Integration

/-! Joint distribution of disjoint induced subgraphs and their independent retention coins. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

instance blockGraphSingletons (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using SimpleGraph.measurable_edgeSet
      (MeasurableSet.singleton G.edgeSet)

theorem restrict_bits {I E B : Type*} [Fintype I] [Fintype E] [Fintype B]
    (j : B × E ↪ I) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : I → Bool) b e => x (j (b,e))) (Measure.pi (fun _ : I => μ))
      (Measure.pi (fun _ : B => Measure.pi (fun _ : E => μ))) := by
  classical
  refine ⟨.of_discrete, Measure.ext_of_singleton (fun y => ?_)⟩
  let box := fun i : I => {v : Bool | ∀ z : B × E, j z = i → v = y z.1 z.2}
  have box_image (z : B × E) : box (j z) = {y z.1 z.2} := by
    rcases z with ⟨b,e⟩; ext v; simp [box, j.injective.eq_iff]
  let indices := Finset.univ.map j
  have eq : (fun (x : I → Bool) b e => x (j (b,e))) ⁻¹' {y} =
      Set.pi (↑indices) box := by
    ext x
    constructor
    · intro h i hi z hz
      have eqx : (fun b e => x (j (b,e))) = y := h
      subst i; exact congrFun (congrFun eqx z.1) z.2
    · intro h
      apply funext; intro b; apply funext; intro e
      exact h (j (b,e)) (Finset.mem_map.mpr ⟨(b,e),Finset.mem_univ _,rfl⟩) (b,e) rfl
  rw [Measure.map_apply .of_discrete (MeasurableSet.singleton _), eq, Measure.pi_pi_finset,
    Measure.pi_singleton]
  simp only [indices, Finset.prod_map, box_image, Measure.pi_singleton]
  exact Fintype.prod_prod_type _

def blockVertex {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (b : Fin B) : Fin m ↪ Fin n :=
  ⟨fun v => J (b,v), fun _ _ h => (Prod.mk.inj (J.injective h)).2⟩

def blockEdge {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) : Fin B × Edge m ↪ Edge n where
  toFun z := ⟨z.2.1.map (blockVertex J z.1), fun hd => z.2.2
    ((Sym2.isDiag_map (blockVertex J z.1).injective).mp hd)⟩
  inj' := by
    rintro ⟨b,⟨e,he⟩⟩ ⟨c,⟨f,hf⟩⟩ h
    have hx := congrArg Subtype.val h
    change e.map (blockVertex J b) = f.map (blockVertex J c) at hx
    obtain ⟨i,hi⟩ : ∃ i : Fin m, i ∈ e := by
      clear hx h he
      induction e using Sym2.ind with | _ i j => exact ⟨i, Sym2.mem_mk_left i j⟩
    have hb : b = c := by
      have hm : blockVertex J b i ∈ f.map (blockVertex J c) := hx ▸ Sym2.mem_map.mpr ⟨i,hi,rfl⟩
      obtain ⟨k,_,hk⟩ := Sym2.mem_map.mp hm
      exact (Prod.mk.inj (J.injective hk)).1.symm
    subst c
    have hef := Sym2.map.injective (blockVertex J b).injective hx
    subst f; rfl

def blockGraph {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (G : Graph n) (b : Fin B) : Graph m :=
  graphOfBits (fun e => graphBits G (blockEdge J (b,e)))

theorem blockGraphs_law {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (p : unitInterval) :
    MeasurePreserving (blockGraph J) (SimpleGraph.binomialRandom (Fin n) p)
      (Measure.pi fun _ : Fin B => SimpleGraph.binomialRandom (Fin m) p) := by
  let bit := bernoulliMeasure true false p
  let μ := fun k => SimpleGraph.binomialRandom (Fin k) p
  have toBits (k : ℕ) : MeasurePreserving graphBits (μ k) (Measure.pi fun _ : Edge k => bit) :=
    ⟨.of_discrete, map_graphBits p⟩
  have ofBits (k : ℕ) : MeasurePreserving graphOfBits (Measure.pi fun _ : Edge k => bit) (μ k) := by
    refine ⟨.of_discrete, ?_⟩
    rw [← (toBits k).map_eq, Measure.map_map .of_discrete .of_discrete]
    exact (show graphOfBits ∘ graphBits = @id (Graph k) from funext (graphCubeEquiv k).left_inv) ▸ Measure.map_id
  exact (measurePreserving_pi _ _ (fun _ : Fin B => ofBits m)).comp
    ((restrict_bits (blockEdge J) bit).comp (toBits n))

def blockCoins (m s : ℕ) (ρ : unitInterval) :=
  setBernoulli ((↑(Finset.univ.powersetCard s : Finset (Finset (Fin m)))) : Set (Finset (Fin m))) ρ

def blockSeedLaw (B m s : ℕ) (ρ : unitInterval) :=
  Measure.pi (fun _ : Fin B => blockCoins m s ρ)

instance (m s : ℕ) (ρ : unitInterval) : IsProbabilityMeasure (blockCoins m s ρ) := by
  unfold blockCoins; infer_instance
instance (B m s : ℕ) (ρ : unitInterval) : IsProbabilityMeasure (blockSeedLaw B m s ρ) := by
  unfold blockSeedLaw; infer_instance

def blockSamples {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n)
    (ω : Graph n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) := (blockGraph J ω.1 b, ω.2 b)

theorem blockSamples_law {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    MeasurePreserving (blockSamples J) (jointLaw n p (blockSeedLaw B m s ρ))
      (Measure.pi fun _ : Fin B => retentionLaw p ρ (Finset.univ.powersetCard s : Finset (Finset (Fin m)))) := by
  let g := SimpleGraph.binomialRandom (Fin m) p
  let c := blockCoins m s ρ
  exact (measurePreserving_arrowProdEquivProdArrow (Graph m) (Set (Finset (Fin m))) (Fin B)
    (fun _ => g) (fun _ => c)).symm.comp
    ((blockGraphs_law J p).prod (MeasurePreserving.id (blockSeedLaw B m s ρ)))

def localCount (m s : ℕ) (ω : Graph m × Set (Finset (Fin m))) : ℕ :=
  (retainedCliques (Finset.univ.powersetCard s) ω).card

def countLaw (m s : ℕ) (p ρ : unitInterval) :=
  (retentionLaw p ρ (Finset.univ.powersetCard s)).map (localCount m s)

instance {m s : ℕ} (p ρ : unitInterval) : IsProbabilityMeasure (countLaw m s p ρ) := by
  unfold countLaw retentionLaw jointLaw
  exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

def blockCounts {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : Graph n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) := localCount m s (blockSamples J ω b)

theorem blockCounts_law {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    MeasurePreserving (blockCounts J s) (jointLaw n p (blockSeedLaw B m s ρ))
      (Measure.pi fun _ : Fin B => countLaw m s p ρ) :=
  (measurePreserving_pi _ _ (fun _ : Fin B => (show MeasurePreserving (localCount m s)
    (retentionLaw p ρ (Finset.univ.powersetCard s)) (countLaw m s p ρ) from ⟨.of_discrete,rfl⟩))).comp
    (blockSamples_law J p ρ s)

theorem blockCount_law {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) (b : Fin B) :
    MeasurePreserving (fun ω => blockCounts J s ω b) (jointLaw n p (blockSeedLaw B m s ρ)) (countLaw m s p ρ) :=
  (measurePreserving_eval _ b).comp (blockCounts_law J p ρ s)

theorem blockCounts_independent {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (p ρ : unitInterval) (s : ℕ) :
    iIndepFun (fun b ω => blockCounts J s ω b) (jointLaw n p (blockSeedLaw B m s ρ)) := by
  have : IsProbabilityMeasure (jointLaw n p (blockSeedLaw B m s ρ)) := by unfold jointLaw; infer_instance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => Measurable.of_discrete.aemeasurable)]
  simpa only [(blockCount_law J p ρ s _).map_eq] using (blockCounts_law J p ρ s).map_eq

theorem blockGraph_adj {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (G : Graph n) (b : Fin B)
    (u v : Fin m) : (blockGraph J G b).Adj u v ↔ G.Adj (blockVertex J b u) (blockVertex J b v) := by
  by_cases h : u=v
  · subst v; simp
  let e : Edge m := ⟨Sym2.mk u v, fun he => h (Sym2.mk_isDiag_iff.mp he)⟩
  change e.1 ∈ (blockGraph J G b).edgeSet ↔ (blockEdge J (b,e)).1 ∈ G.edgeSet
  exact (mem_graphOfBits _ _).trans (graphBits_true _ _)

theorem block_clique_iff {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (G : Graph n) (b : Fin B) (S : Finset (Fin m)) :
    G.IsClique (↑(S.map (blockVertex J b))) ↔ (blockGraph J G b).IsClique (↑S) := by
  constructor
  · intro h i hi j hj hij
    exact (blockGraph_adj _ _ _ _ _).mpr (h (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      (Finset.mem_map.mpr ⟨j,hj,rfl⟩) ((blockVertex J b).injective.ne hij))
  · intro h i hi j hj hij
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hj
    exact (blockGraph_adj _ _ _ _ _).mp (h hu hv (fun e => hij (congrArg _ e)))

open Classical in
def blockCandidates {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (R : Fin B → Set (Finset (Fin m))) (b : Fin B) :=
  ((Finset.univ.powersetCard s).filter (· ∈ R b)).map (Finset.mapEmbedding (blockVertex J b)).toEmbedding

theorem counted_blockCandidates {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : Graph n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) :
    counted ω.1 (blockCandidates J s ω.2 b) =
      (retainedCliques (Finset.univ.powersetCard s) (blockSamples J ω b)).map
        (Finset.mapEmbedding (blockVertex J b)).toEmbedding := by
  classical
  have hcl (S : Finset (Fin m)) : ω.1.IsClique (blockVertex J b '' (↑S : Set (Fin m))) ↔
      (blockGraph J ω.1 b).IsClique (↑S) := by simpa only [Finset.coe_map] using block_clique_iff J ω.1 b S
  unfold blockCandidates counted retainedCliques blockSamples
  rw [Finset.filter_map]
  simp [Finset.filter_filter, hcl]

theorem blockCandidates_card {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (R : Fin B → Set (Finset (Fin m))) (b : Fin B) (T : Finset (Fin n)) (h : T ∈ blockCandidates J s R b) :
    T.card = s := by
  classical
  obtain ⟨S,hS,rfl⟩ := Finset.mem_map.mp h
  exact (Finset.card_map _).trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

theorem count_eq_blockCounts {n B m : ℕ} (J : Fin B × Fin m ↪ Fin n) (s : ℕ)
    (ω : Graph n × (Fin B → Set (Finset (Fin m)))) (b : Fin B) :
    (counted ω.1 (blockCandidates J s ω.2 b)).card = blockCounts J s ω b := by
  rw [counted_blockCandidates,Finset.card_map]; rfl

end CliqueSearch
