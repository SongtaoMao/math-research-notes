import PlantedColoring.DiagramMoments

/-! A spanning forest of the forced-equality graph realizes its component
rank by ordinary oriented edges. Their equivalence closure is exactly the
reachability relation of the original graph. -/
noncomputable section
open scoped Classical
namespace PlantedColoring.ForcedForest
open PlantedColoring.DiagramMoments
variable {U : Type*}

/-- Choose one maximal acyclic spanning subgraph, preserving isolated vertices. -/
def forest (G : SimpleGraph U) : SimpleGraph U :=
  Classical.choose G.exists_isAcyclic_reachable_eq_le

theorem forest_le (G : SimpleGraph U) : forest G ≤ G :=
  (Classical.choose_spec G.exists_isAcyclic_reachable_eq_le).1

theorem forest_acyclic (G : SimpleGraph U) : (forest G).IsAcyclic :=
  (Classical.choose_spec G.exists_isAcyclic_reachable_eq_le).2.1

theorem forest_reachable (G : SimpleGraph U) : (forest G).Reachable = G.Reachable :=
  (Classical.choose_spec G.exists_isAcyclic_reachable_eq_le).2.2

theorem forest_maximal (G : SimpleGraph U) : Maximal (fun H => H ≤ G ∧ H.IsAcyclic) (forest G) :=
  (G.maximal_isAcyclic_iff_reachable_eq (forest_le G) (forest_acyclic G)).mpr (forest_reachable G)

theorem edge_count [Fintype U] (G : SimpleGraph U) : (forest G).edgeFinset.card = forcedRank G := by
  rw [← forest_rank _ (forest_acyclic G)]
  unfold forcedRank SimpleGraph.ConnectedComponent
  rw [forest_reachable]

theorem edge_type_card [Fintype U] (G : SimpleGraph U) : Fintype.card (forest G).edgeSet = forcedRank G :=
  (forest G).edgeFinset_card.symm.trans (edge_count G)

/-- An arbitrary but coherent orientation of each forest edge. -/
def tail (G : SimpleGraph U) (e : (forest G).edgeSet) : U := e.val.out.1
def head (G : SimpleGraph U) (e : (forest G).edgeSet) : U := e.val.out.2

theorem edge_endpoints (G : SimpleGraph U) (e : (forest G).edgeSet) :
    s(tail G e,head G e) = e.val := e.val.out_eq

theorem endpoints_adj (G : SimpleGraph U) (e : (forest G).edgeSet) :
    (forest G).Adj (tail G e) (head G e) := by
  apply ((forest G).mem_edgeSet).mp
  rw [edge_endpoints]
  exact e.property

abbrev Linked (G : SimpleGraph U) (x y : U) :=
  Relation.EqvGen (fun u v => ∃ e : (forest G).edgeSet, tail G e = u ∧ head G e = v) x y

private theorem forest_adj_linked (G : SimpleGraph U) {x y : U} (h : (forest G).Adj x y) : Linked G x y := by
  let e : (forest G).edgeSet := ⟨s(x,y),h⟩
  have he : s(tail G e,head G e) = s(x,y) := edge_endpoints G e
  rcases Sym2.eq_iff.mp he with hh|hh
  · exact .rel x y ⟨e,hh⟩
  · exact .symm y x (.rel y x ⟨e,hh⟩)

theorem reachable_linked (G : SimpleGraph U) {x y : U} (h : G.Reachable x y) : Linked G x y := by
  rw [← forest_reachable G] at h
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons h _ ih => exact .trans _ _ _ (forest_adj_linked G h) ih

theorem adj_linked (G : SimpleGraph U) {x y : U} (h : G.Adj x y) :
    Relation.EqvGen (fun u v => ∃ e : (forest G).edgeSet, tail G e = u ∧ head G e = v) x y :=
  reachable_linked G h.reachable

theorem linked_iff_reachable (G : SimpleGraph U) {x y : U} : Linked G x y ↔ G.Reachable x y := by
  constructor
  · intro h
    induction h with
    | rel u v h => obtain ⟨e,rfl,rfl⟩ := h; exact (forest_le G (endpoints_adj G e)).reachable
    | refl => exact .refl _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · exact reachable_linked G

end PlantedColoring.ForcedForest
