import PlantedColoring.Catalogue

import PlantedColoring.Bridges

import PlantedColoring.PatternCount

/-! The connected components with at least one edge, retaining the original
host labels. Isolated host vertices never enter the moment bounds. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.Components
open GraphLaw LowDegrees LeadingPatterns
variable {n : ℕ}
abbrev E (n : ℕ) := Edge (Fin n)

def label (S : Finset (E n)) (e : E n) := (patternGraph S).connectedComponentMk e.val.1

def labels (S : Finset (E n)) := S.image (label S)
abbrev Index (S : Finset (E n)) := ↥(labels S)

def part (S : Finset (E n)) (i : Index S) : Finset (E n) := S.filter (label S · = i.val)

theorem part_nonempty (S : Finset (E n)) (i : Index S) : (part S i).Nonempty := by
  obtain ⟨e,he,hi⟩ := Finset.mem_image.mp i.property
  exact ⟨e,Finset.mem_filter.mpr ⟨he,hi⟩⟩

theorem partition_product {M : Type*} [CommMonoid M] (S : Finset (E n)) (f : E n → M) :
    (∏ i : Index S, ∏ e ∈ part S i, f e) = ∏ e ∈ S, f e := by
  rw [show (∏ i : Index S, ∏ e ∈ part S i, f e) =
      ∏ j ∈ labels S, ∏ e ∈ S.filter (label S · = j), f e from Finset.prod_coe_sort (labels S) (fun j => ∏ e ∈ S.filter (label S · = j), f e)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _

private theorem end_label (S : Finset (E n)) {e : E n} (h : e ∈ S) :
    (patternGraph S).connectedComponentMk e.val.2 = label S e :=
  SimpleGraph.ConnectedComponent.eq.mpr (((Catalogue.mem_iff_adj ..).mp h).symm.reachable)

theorem vertex_mem (S : Finset (E n)) (i : Index S) (u : Fin n) :
    u ∈ edgeVertices (part S i) ↔ u ∈ edgeVertices S ∧ (patternGraph S).connectedComponentMk u = i.val := by
  constructor
  · intro h
    obtain ⟨e,he,hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hS,hi⟩ := Finset.mem_filter.mp he
    refine ⟨Finset.mem_biUnion.mpr ⟨e,hS,hu⟩,?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hh
    · exact hi
    · rw [Finset.mem_singleton.mp hh]; exact (end_label S hS).trans hi
  · rintro ⟨hu,hi⟩
    obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hu
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,hm⟩
    rcases Finset.mem_insert.mp hm with rfl | hh
    · exact hi
    · rw [Finset.mem_singleton.mp hh] at hi
      exact (end_label S he).symm.trans hi

theorem disjoint_parts (S : Finset (E n)) {i j : Index S} (h : i ≠ j) :
    Disjoint (edgeVertices (part S i)) (edgeVertices (part S j)) := by
  apply Finset.disjoint_left.mpr
  intro u hi hj
  exact h (Subtype.ext (((vertex_mem ..).mp hi).2.symm.trans ((vertex_mem ..).mp hj).2))

theorem edge_count (S : Finset (E n)) : (∑ i : Index S,(part S i).card) = S.card := by
  rw [show (∑ i : Index S,(part S i).card) =
      ∑ j ∈ labels S,(S.filter (label S · = j)).card from Finset.sum_coe_sort (labels S) (fun j => (S.filter (label S · = j)).card)]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ h => Finset.mem_image_of_mem _ h)).symm

theorem vertex_count (S : Finset (E n)) :
    (∑ i : Index S,(edgeVertices (part S i)).card) = (edgeVertices S).card := by
  have eq (i : Index S) : edgeVertices (part S i) =
      (edgeVertices S).filter (fun u => (patternGraph S).connectedComponentMk u = i.val) := by
    ext u
    simpa only [Finset.mem_filter] using vertex_mem S i u
  simp_rw [eq]
  rw [Finset.sum_coe_sort (labels S) (fun i => ((edgeVertices S).filter (fun u => (patternGraph S).connectedComponentMk u = i)).card)]
  apply (Finset.card_eq_sum_card_fiberwise _).symm
  intro x hx
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_image.mpr ⟨e,he,?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hh
  · rfl
  · rw [Finset.mem_singleton.mp hh]; exact (end_label S he).symm

private def componentHom (S : Finset (E n)) (i : Index S) :
    i.val.toSimpleGraph →g patternGraph (part S i) where
  toFun := Subtype.val
  map_rel' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨e,he,ha | ha⟩
    · refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,Or.inl ha⟩
      exact (show label S e = _ by unfold label; rw [ha]; rfl) |>.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff ..).mp hx)
    · refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,Or.inr ha⟩
      exact (show label S e = _ by unfold label; rw [ha]; rfl) |>.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff ..).mp hy)

theorem connected_part (S : Finset (E n)) (i : Index S) {u v : Fin n}
    (hu : u ∈ edgeVertices (part S i)) (hv : v ∈ edgeVertices (part S i)) :
    (patternGraph (part S i)).Reachable u v := by
  let x : i.val := ⟨u,(SimpleGraph.ConnectedComponent.mem_supp_iff ..).mpr ((vertex_mem ..).mp hu).2⟩
  let y : i.val := ⟨v,(SimpleGraph.ConnectedComponent.mem_supp_iff ..).mpr ((vertex_mem ..).mp hv).2⟩
  exact (i.val.connected_toSimpleGraph.preconnected x y).map (componentHom S i)

theorem even_part (S : Finset (E n)) (i : Index S)
    (h : ∀ u, Even (Switching.degree (endpoints S) u)) :
    ∀ u, Even (Switching.degree (endpoints (part S i)) u) := by
  intro u
  rw [degree_count]
  by_cases hu : (patternGraph S).connectedComponentMk u = i.val
  · have eq : (part S i).filter (fun e => u = e.val.1 ∨ u = e.val.2) =
        S.filter (fun e => u = e.val.1 ∨ u = e.val.2) := by
      ext e
      simp only [part,Finset.mem_filter]
      constructor
      · rintro ⟨⟨he,_⟩,hm⟩; exact ⟨he,hm⟩
      · rintro ⟨he,hm⟩
        refine ⟨⟨he,?_⟩,hm⟩
        rcases hm with rfl | rfl
        · exact hu
        · exact (end_label S he).symm.trans hu
    rw [eq,← degree_count]
    exact h u
  · have eq : (part S i).filter (fun e => u = e.val.1 ∨ u = e.val.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e h
      obtain ⟨he,hm⟩ := Finset.mem_filter.mp h
      have hv : u ∈ edgeVertices (part S i) := Finset.mem_biUnion.mpr ⟨e,he,by
        rcases hm with rfl | rfl <;> simp⟩
      exact hu ((vertex_mem ..).mp hv).2
    simp [eq]

/-- Edge coordinates for any simple graph whose vertices are numbered. -/
def edgesOf {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (E m) :=
  Finset.univ.filter fun e => G.Adj e.val.1 e.val.2

theorem graph_edgesOf {m : ℕ} (G : SimpleGraph (Fin m)) : patternGraph (edgesOf G) = G := by
  ext x y
  constructor
  · rintro ⟨e,he,h | h⟩ <;> have he := (Finset.mem_filter.mp he).2 <;> rw [h] at he
    · exact he
    · exact he.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with h' | h'
    · exact ⟨⟨(x,y),h'⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Or.inl rfl⟩
    · exact ⟨⟨(y,x),h'⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩,Or.inr rfl⟩

end PlantedColoring.Components
