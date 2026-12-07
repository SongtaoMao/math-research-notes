import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Abel

/-!
# Incidence cycles for the colorability planting

The vertices and edges below are finite types with arbitrary oriented endpoints.
Orient the insertion incidences from host vertices toward insertion occurrences.
An auxiliary edge across two groups has two occurrences, hence an incidence
square. We prove a cardinal inequality by constructing independent circulations
along shortest paths in the group graph. This works over any field.
-/
namespace PlantedColoring.Incidence

variable {V E : Type*}

/-- Undirected connectivity of the edges with the specified endpoints. -/
def Connected (tail head : E → V) : Prop :=
  ∀ x y, Relation.EqvGen (fun u v => ∃ e, tail e = u ∧ head e = v) x y

private theorem constant_of_connected {tail head : E → V}
    (hc : Connected tail head) {A : Type*} {f : V → A}
    (hf : ∀ e, f (tail e) = f (head e)) (x y : V) : f x = f y := by
  induction hc x y with
  | rel u v hr => obtain ⟨e, rfl, rfl⟩ := hr; exact hf e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The four distinct incidences of two distinct host vertices with the same
two distinct insertion occurrences. Vertex inequalities are recorded because
the underlying oriented multigraph may have parallel edges. -/
structure Square (tail head : E → V) where
  tl : E
  tr : E
  bl : E
  br : E
  sameTop : tail tl = tail tr
  sameBottom : tail bl = tail br
  sameLeft : head tl = head bl
  sameRight : head tr = head br
  diffRows : tail tl ≠ tail bl
  diffCols : head tl ≠ head tr

variable (K : Type*) [Field K]

/-- The signed vertex-by-edge incidence matrix. -/
def boundary [DecidableEq V] (tail head : E → V) : Matrix V E K :=
  fun v e => (if v = tail e then 1 else 0) - (if v = head e then 1 else 0)

private theorem gradient [Fintype V] [DecidableEq V] (tail head : E → V)
    (f : V → K) (e : E) :
    ((boundary K tail head).transpose.mulVecLin f) e = f (tail e) - f (head e) := by
  classical
  change ∑ v, ((if v = tail e then 1 else 0) - (if v = head e then 1 else 0)) * f v = _
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- For a connected graph, a potential with zero gradient is determined by
its value at one vertex. Rank--nullity bounds the rank of the boundary. -/
theorem connected_rank [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hc : Connected tail head) (root : V) :
    Fintype.card V ≤ (boundary K tail head).rank + 1 := by
  classical
  let b := (boundary K tail head).transpose.mulVecLin
  let ev : b.ker →ₗ[K] K := (LinearMap.proj root).comp b.ker.subtype
  have inj : Function.Injective ev := by
    intro f g eq
    apply Subtype.ext
    funext v
    have fixed (z : b.ker) : z.val v = z.val root := by
      apply constant_of_connected hc
      intro e
      have he := congrFun ((LinearMap.mem_ker.mp z.property) : b z.val = 0) e
      exact sub_eq_zero.mp ((gradient K tail head z.val e).symm.trans he)
    exact (fixed f).trans ((show f.val root = g.val root from eq).trans (fixed g).symm)
  have hd : Module.finrank K b.ker ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have hr := b.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hr
  have htr : Module.finrank K b.range = (boundary K tail head).rank :=
    (boundary K tail head).rank_transpose
  omega

namespace Square
variable {tail head : E → V} [DecidableEq E]

/-- A signed four-cycle, with signs positive on its diagonal. -/
noncomputable def circulation (s : Square tail head) : E → K :=
  Pi.single s.tl 1 - Pi.single s.tr 1 - Pi.single s.bl 1 + Pi.single s.br 1

theorem mem_kernel [Fintype V] [Fintype E] [DecidableEq V]
    (s : Square tail head) :
    s.circulation K ∈ (boundary K tail head).mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  simp only [circulation, map_sub, map_add, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  funext v
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.col, Matrix.transpose_apply, boundary,
    s.sameTop, s.sameBottom, s.sameLeft, s.sameRight]
  abel

theorem pivot (s : Square tail head) : s.circulation K s.tl = 1 := by
  have htr : s.tl ≠ s.tr := fun h => s.diffCols (congrArg head h)
  have hbl : s.tl ≠ s.bl := fun h => s.diffRows (congrArg tail h)
  have hbr : s.tl ≠ s.br := fun h => s.diffRows ((congrArg tail h).trans s.sameBottom.symm)
  simp [circulation, htr, hbl, hbr]

theorem zero_of_other_row (s : Square tail head) (e : E)
    (h₁ : tail e ≠ tail s.tl) (h₂ : tail e ≠ tail s.bl) :
    s.circulation K e = 0 := by
  have a : e ≠ s.tl := fun h => h₁ (congrArg tail h)
  have b : e ≠ s.tr := fun h => h₁ ((congrArg tail h).trans s.sameTop.symm)
  have c : e ≠ s.bl := fun h => h₂ (congrArg tail h)
  have d : e ≠ s.br := fun h => h₂ ((congrArg tail h).trans s.sameBottom.symm)
  simp [circulation, a, b, c, d]

end Square
section GroupCycles

variable {G : Type*} {tail head : E → V}

/-- For each non-root vertex, a shortest walk to the root supplies a neighbor
strictly closer to it. This gives the tree needed for the independent cycles. -/
private theorem predecessor {A : SimpleGraph G} (hc : A.Connected) (root v : G)
    (ne : v ≠ root) : ∃ u, A.Adj v u ∧ A.dist u root < A.dist v root := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (ne rfl).elim
  | cons he rest =>
    refine ⟨_, he, ?_⟩
    have h := A.dist_le rest
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- A family indexed by child groups, with square rows in the child and
one strictly shallower parent group. A nonzero linear combination has
a surviving incidence at a deepest child in its support. -/
theorem independent_group_squares [DecidableEq E] {I : Type*} [Fintype I]
    (S : I → Square tail head) (label : V → G) (depth : G → ℕ)
    (children : Function.Injective (fun i => label (tail (S i).tl)))
    (deeper : ∀ i, depth (label (tail (S i).bl)) < depth (label (tail (S i).tl))) :
    LinearIndependent K (fun i => (S i).circulation K) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c eq i
  by_contra hi
  let supp := Finset.univ.filter (fun j => c j ≠ 0)
  have mem (j : I) : j ∈ supp ↔ c j ≠ 0 := by simp [supp]
  obtain ⟨m,hm,hmax⟩ := supp.exists_max_image (fun j => depth (label (tail (S j).tl)))
    ⟨i,(mem i).mpr hi⟩
  have eqAt := congrFun eq (S m).tl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eqAt
  rw [Finset.sum_eq_single m] at eqAt
  · rw [Square.pivot, mul_one] at eqAt
    exact (mem m).mp hm eqAt
  · intro j _ hne
    by_cases hj : c j = 0
    · simp [hj]
    · have avoidChild : tail (S m).tl ≠ tail (S j).tl := by
        intro h
        exact hne ((children (congrArg label h)).symm)
      have avoidParent : tail (S m).tl ≠ tail (S j).bl := by
        intro h
        have hp := deeper j
        rw [← h] at hp
        exact (Nat.not_lt_of_ge (hmax j ((mem j).mpr hj))) hp
      rw [Square.zero_of_other_row _ _ _ avoidChild avoidParent, mul_zero]
  · simp

/-- A connected auxiliary graph supplies independent circulations: every
auxiliary link is realized by an incidence square with these endpoint groups. -/
theorem kernel_bound_from_group_graph [Fintype G] [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] (label : V → G) (A : SimpleGraph G)
    (hc : A.Connected)
    (links : ∀ {g h}, A.Adj g h → ∃ s : Square tail head,
       label (tail s.tl) = g ∧ label (tail s.bl) = h)
    (root : G) :
    Fintype.card G - 1 ≤ Module.finrank K (boundary K tail head).mulVecLin.ker := by
  classical
  let I := {g : G // g ≠ root}
  have wit (g : I) : ∃ s : Square tail head,
      label (tail s.tl) = g.val ∧ A.dist (label (tail s.bl)) root < A.dist g.val root := by
    obtain ⟨u,he,hu⟩ := predecessor hc root g.val g.property
    obtain ⟨s,hs,ht⟩ := links he
    exact ⟨s,hs,ht ▸ hu⟩
  choose S child parent using wit
  have ind := independent_group_squares K S label (fun g => A.dist g root)
    (by intro i j h; exact Subtype.ext ((child i).symm.trans (h.trans (child j))))
    (by intro i; rw [child i]; exact parent i)
  let b := (boundary K tail head).mulVecLin
  let v : I → b.ker := fun i => ⟨(S i).circulation K,(S i).mem_kernel K⟩
  have ind' : LinearIndependent K v := LinearIndependent.of_comp b.ker.subtype ind
  have hcard := ind'.fintype_card_le_finrank
  have hi : Fintype.card I = Fintype.card G - 1 := by
    change Fintype.card {g : G // ¬ g = root} = _
    rw [Fintype.card_subtype_compl]
    simp
  simpa [hi] using hcard

/-- Combine the independent group cycles with the rank of a connected
boundary: the incidence graph has at least |V| + |G| - 2 edges. -/
theorem incidence_edge_count [Fintype G] [Fintype E] [Fintype V] [DecidableEq E]
    [DecidableEq V] {tail head : E → V} (hc : Connected tail head) (base : V)
    (label : V → G) (A : SimpleGraph G) (ha : A.Connected)
    (links : ∀ {g h}, A.Adj g h → ∃ s : Square tail head,
       label (tail s.tl) = g ∧ label (tail s.bl) = h) (root : G) :
    Fintype.card V + Fintype.card G ≤ Fintype.card E + 2 := by
  have hr := connected_rank ℚ hc base
  have hk := kernel_bound_from_group_graph ℚ label A ha links root
  have hn := (boundary ℚ tail head).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hn
  change (boundary ℚ tail head).rank + _ = _ at hn
  omega

end GroupCycles
section Diagrams

variable {H C R G : Type*}

/-- Host--copy incidences, together with the forced spanning-forest edges.
Copies are indexed by occurrence in the moment expansion. -/
abbrev DiagramEdge (vertices : C → Finset H) (R : Type*) :=
  R ⊕ (Σ c : C, {x : H // x ∈ vertices c})

def diagTail (vertices : C → Finset H) (start : R → H) :
    DiagramEdge vertices R → H ⊕ C
  | .inl r => .inl (start r)
  | .inr z => .inl z.2.val

def diagHead (vertices : C → Finset H) (finish : R → H) :
    DiagramEdge vertices R → H ⊕ C
  | .inl r => .inl (finish r)
  | .inr z => .inr z.1

/-- The group graph consists of the cross-group pilot edges used by copies. -/
def groupGraph (group : H → G) (pilot : C → SimpleGraph H) : SimpleGraph G where
  Adj g h := g ≠ h ∧ ∃ c x y, (pilot c).Adj x y ∧ group x = g ∧ group y = h
  symm := by
    constructor
    rintro g h ⟨hne,c,x,y,hxy,rfl,rfl⟩
    exact ⟨hne.symm,c,y,x,hxy.symm,rfl,rfl⟩
  loopless := by constructor; intro g hg; exact hg.1 rfl

private theorem pilot_reach {group : H → G} {pilot : C → SimpleGraph H}
    {c : C} {x y : H} (hr : (pilot c).Reachable x y) :
    (groupGraph group pilot).Reachable (group x) (group y) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .rfl
  | @cons x z y ha _ ih =>
    apply SimpleGraph.Reachable.trans _ ih
    by_cases hz : group x = group z
    · rw [hz]
    · exact SimpleGraph.Adj.reachable
        (show (groupGraph group pilot).Adj (group x) (group z) from ⟨hz,c,x,z,ha,rfl,rfl⟩)

private theorem group_connected (vertices : C → Finset H)
    (start finish : R → H) (group : H → G) (pilot : C → SimpleGraph H)
    (anchor : C → H) (memAnchor : ∀ c, anchor c ∈ vertices c)
    (onto : Function.Surjective group) (base : H)
    (forcedGroup : ∀ r, group (start r) = group (finish r))
    (within : ∀ c x y, x ∈ vertices c → y ∈ vertices c → (pilot c).Reachable x y)
    (connected : Connected (diagTail vertices start) (diagHead vertices finish)) :
    (groupGraph group pilot).Connected := by
  let A := groupGraph group pilot
  let label := Sum.elim group (fun c => group (anchor c))
  have cross (e : DiagramEdge vertices R) :
      A.Reachable (label (diagTail vertices start e)) (label (diagHead vertices finish e)) := by
    cases e with
    | inl r => change A.Reachable (group (start r)) (group (finish r))
               rw [forcedGroup r]
    | inr z => exact pilot_reach (within z.1 z.2.val (anchor z.1) z.2.property (memAnchor z.1))
  have reach (u v : H ⊕ C) : A.Reachable (label u) (label v) := by
    induction connected u v with
    | rel _ _ hr => obtain ⟨e,rfl,rfl⟩ := hr; exact cross e
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  exact (SimpleGraph.connected_iff_exists_forall_reachable (G := A)).mpr (by
    refine ⟨group base, ?_⟩
    intro g
    obtain ⟨x,rfl⟩ := onto g
    exact reach (.inl base) (.inl x))

/-- The combinatorial incidence inequality. In the application, `H` has
`v+w` hosts, `G` has `h+w` groups (original components and singleton outside
vertices), and `R` indexes the `r` edges of the forced spanning forest.

The premises are local graph facts: each copy remains connected after its root
is removed; its pilot endpoints are in the copy; forced edges stay in one
group; every cross-group pilot edge has even multiplicity. The other two
premises are nonemptiness of each copy and connectivity of the actual incidence
graph. No rank, cycle independence, or auxiliary spanning tree is assumed. -/
theorem diagram_incidence_rank
    [Fintype H] [Fintype C] [Fintype R] [Fintype G] [DecidableEq H] [DecidableEq C]
    (vertices : C → Finset H) (start finish : R → H) (group : H → G)
    (pilot : C → SimpleGraph H) [∀ c, DecidableRel (pilot c).Adj]
    (base : H) (onto : Function.Surjective group)
    (nonemptyCopy : ∀ c, (vertices c).Nonempty)
    (forcedGroup : ∀ r, group (start r) = group (finish r))
    (within : ∀ c x y, x ∈ vertices c → y ∈ vertices c → (pilot c).Reachable x y)
    (ends : ∀ c x y, (pilot c).Adj x y → x ∈ vertices c ∧ y ∈ vertices c)
    (parity : ∀ x y, group x ≠ group y → Even ((Finset.univ.filter
        (fun c => (pilot c).Adj x y)).card))
    (connected : Connected (diagTail vertices start) (diagHead vertices finish)) :
    Fintype.card H + Fintype.card G ≤
      Fintype.card R + (∑ c, ((vertices c).card - 1)) + 2 := by
  classical
  choose anchor memAnchor using nonemptyCopy
  let A := groupGraph group pilot
  let label : H ⊕ C → G := Sum.elim group (fun c => group (anchor c))
  have hc := group_connected vertices start finish group pilot anchor memAnchor onto
    base forcedGroup within connected
  have links {g h} (ha : A.Adj g h) : ∃ s : Square (diagTail vertices start) (diagHead vertices finish),
      label (diagTail vertices start s.tl) = g ∧ label (diagTail vertices start s.bl) = h := by
    obtain ⟨hne,c,x,y,he,rfl,rfl⟩ := ha
    obtain ⟨cx,cy⟩ := ends c x y he
    have hj : ∃ j, j ≠ c ∧ (pilot j).Adj x y := by
      by_contra! hz
      have one : Finset.univ.filter (fun j => (pilot j).Adj x y) = {c} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hh => by_contra fun hn => hz j hn hh, fun h => h ▸ he⟩
      have hp := parity x y hne
      rw [one, Finset.card_singleton] at hp
      exact (by decide : ¬ Even (1 : ℕ)) hp
    obtain ⟨j,hj,hp⟩ := hj
    obtain ⟨jx,jy⟩ := ends j x y hp
    let s : Square (diagTail vertices start) (diagHead vertices finish) :=
      { tl := .inr ⟨c,x,cx⟩
        tr := .inr ⟨j,x,jx⟩
        bl := .inr ⟨c,y,cy⟩
        br := .inr ⟨j,y,jy⟩
        sameTop := rfl
        sameBottom := rfl
        sameLeft := rfl
        sameRight := rfl
        diffRows := fun eq => hne (congrArg group (Sum.inl.inj eq))
        diffCols := fun eq => hj (Sum.inr.inj eq).symm }
    exact ⟨s,rfl,rfl⟩
  have hk := incidence_edge_count connected (.inl base) label A hc @links (group base)
  change Fintype.card (H ⊕ C) + Fintype.card G ≤ Fintype.card (DiagramEdge vertices R) + 2 at hk
  simp only [DiagramEdge, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe] at hk
  have hcount : (∑ c, ((vertices c).card - 1)) + Fintype.card C = ∑ c, (vertices c).card := by
    calc
      _ = ∑ c, (((vertices c).card - 1) + 1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun c _ => by
        have hp := Finset.card_pos.mpr (show (vertices c).Nonempty from ⟨_,memAnchor c⟩)
        omega)
  omega

/-- The exact additive form of the paper's inequality after substituting the
number of host vertices and the number of groups. The additive form avoids
truncation of natural subtraction. -/
theorem incidence_rank_substitution {hosts groups forced costs v w h : ℕ}
    (bound : hosts + groups ≤ forced + costs + 2)
    (hostCount : hosts = v + w) (groupCount : groups = h + w) :
    v + 2*w + h ≤ forced + costs + 2 := by omega

end Diagrams
end PlantedColoring.Incidence
