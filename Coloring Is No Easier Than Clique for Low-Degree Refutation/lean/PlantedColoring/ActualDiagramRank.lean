import PlantedColoring.DiagramConnectivity

import PlantedColoring.LeadingPatterns

import PlantedColoring.Bridges

import PlantedColoring.PatternCount

import PlantedColoring.ForcedForest

/-! The incidence graph on exactly the host vertices and inserted occurrences of an actual diagram. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.ActualDiagramRank
open Finset
open PlantedColoring.DiagramMoments PlantedColoring.RawExpansion PlantedColoring.DiagramConnectivity
open PlantedColoring.LeadingPatterns (edgeVertices insertionVertices)
open PlantedColoring.GraphLaw (Edge)
open PlantedColoring.Incidence
variable {V J H : Type*} [LinearOrder V] [Fintype V] [Fintype J]
  {S : J → Finset (Edge V)} {copies : Copies V H}

def bases (S : J → Finset (Edge V)) : Finset V := univ.biUnion fun j => edgeVertices (S j)
def used (d : (j : J) → Diagram copies (S j)) : Finset V := univ.biUnion fun j => insertionVertices (d j)
def extra (d : (j : J) → Diagram copies (S j)) : Finset V := used d \ bases S
def active (d : (j : J) → Diagram copies (S j)) : Finset V := bases S ∪ extra d

def insertion {e : Edge V} (v : Choice copies e) : Bool :=
  match v with | .inl _ => false | .inr _ => true

def copyEdges {e : Edge V} (v : Choice copies e) : Finset (Edge V) :=
  match v with | .inl _ => ∅ | .inr x => x.2.val

abbrev ins (d : (j : J) → Diagram copies (S j)) :=
  {b : Root S // insertion (d b.1 b.2) = true}

omit [Fintype V] in
private theorem base_mem {j : J} {x : V} (hx : x ∈ edgeVertices (S j)) : x ∈ bases S :=
  mem_biUnion.mpr ⟨j,mem_univ _,hx⟩

omit [Fintype V] in
private theorem ends_mem {F : Finset (Edge V)} {p : Edge V} (hp : p ∈ F) :
    p.val.1 ∈ edgeVertices F ∧ p.val.2 ∈ edgeVertices F :=
  ⟨mem_biUnion.mpr ⟨_,hp,mem_insert_self ..⟩,mem_biUnion.mpr ⟨_,hp,by simp⟩⟩

def leftEnd (S : J → Finset (Edge V)) (j : J) (e : S j) : edgeVertices (S j) :=
  ⟨e.val.val.1,(ends_mem e.property).1⟩
def rightEnd (S : J → Finset (Edge V)) (j : J) (e : S j) : edgeVertices (S j) :=
  ⟨e.val.val.2,(ends_mem e.property).2⟩

def forcedGraph (d : (j : J) → Diagram copies (S j)) (j : J) :=
  equalGraph (fun e => forced (d j e)) (leftEnd S j) (rightEnd S j)

omit [Fintype V] in
private theorem selected_active (d : (j : J) → Diagram copies (S j)) (j : J) (e : S j)
    {v : V} (hv : v ∈ edgeVertices (copyEdges (d j e))) : v ∈ active d := by
  have hu : v ∈ used d := by
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,mem_biUnion.mpr ⟨e,mem_univ _,?_⟩⟩
    rcases he : d j e with a|x
    · simp [copyEdges,he,edgeVertices] at hv
    · simpa only [copyEdges,he] using hv
  by_cases hb : v ∈ bases S
  · exact mem_union_left _ hb
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hb⟩)

def name (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)] (x : V) : active d :=
  if hx : x ∈ active d then ⟨x,hx⟩ else Classical.arbitrary _

omit [Fintype V] in
@[simp] private theorem name_val (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (x : V) (h : x ∈ active d) : (name d x).val = x := by simp [name,h]

omit [Fintype V] in
private theorem base_active (d : (j : J) → Diagram copies (S j)) {j : J} {x : V}
    (hx : x ∈ edgeVertices (S j)) : x ∈ active d := mem_union_left _ (base_mem hx)

def baseName (d : (j : J) → Diagram copies (S j)) (j : J) (x : edgeVertices (S j)) : active d :=
  ⟨x.val,base_active d x.property⟩

def group (d : (j : J) → Diagram copies (S j)) (x : active d) : J ⊕ (extra d) :=
  if h : ∃ j, x.val ∈ edgeVertices (S j) then .inl h.choose
  else .inr ⟨x.val,(mem_union.mp x.property).resolve_left (fun hb =>
    h (by obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb; exact ⟨j,hj⟩))⟩

omit [Fintype V] in
theorem group_base (d : (j : J) → Diagram copies (S j))
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (j : J) (x : edgeVertices (S j)) : group d (baseName d j x) = .inl j := by
  have hh : ∃ k, x.val ∈ edgeVertices (S k) := ⟨j,x.property⟩
  unfold group
  split
  next h =>
    congr 1
    by_contra hn
    exact Finset.disjoint_left.mp (disjoint _ _ hn) h.choose_spec x.property
  next h => exact (h hh).elim

omit [Fintype V] in
private theorem group_surj (d : (j : J) → Diagram copies (S j))
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (nonempty : ∀ j, (S j).Nonempty) : Function.Surjective (group d) := by
  rintro (j | ⟨x,hx⟩)
  · obtain ⟨e,he⟩ := nonempty j
    exact ⟨_,group_base d disjoint j (leftEnd S j ⟨e,he⟩)⟩
  · refine ⟨⟨x,mem_union_right _ hx⟩,?_⟩
    have hn : ¬ ∃ j, x ∈ edgeVertices (S j) := fun ⟨j,hj⟩ => (mem_sdiff.mp hx).2 (base_mem hj)
    simp only [group,dif_neg hn]

def copyVertices (d : (j : J) → Diagram copies (S j)) (c : ins d) : Finset (active d) :=
  univ.filter fun x => x.val ∈ edgeVertices (copyEdges (d c.val.1 c.val.2))

omit [Fintype V] in
private theorem cv_card (d : (j : J) → Diagram copies (S j)) (c : ins d) :
    (copyVertices d c).card = (edgeVertices (copyEdges (d c.val.1 c.val.2))).card := by
  apply Finset.card_bij' (fun x _ => x.val) (fun y hy => ⟨y,selected_active d _ _ hy⟩)
  · intro x _; rfl
  · intro y _; rfl
  · intro x hx; exact (mem_filter.mp hx).2
  · intro y hy; exact mem_filter.mpr ⟨mem_univ _,hy⟩

def pilot (d : (j : J) → Diagram copies (S j)) (c : ins d) : SimpleGraph (active d) :=
  (LowDegrees.patternGraph (pilots (d c.val.1 c.val.2))).comap Subtype.val

omit [Fintype V] [Fintype J] in
private theorem has_copy (d : (j : J) → Diagram copies (S j)) (c : ins d) :
    ∃ x : copyType copies c.val.2.val, d c.val.1 c.val.2 = .inr x := by
  rcases he : d c.val.1 c.val.2 with a|x
  · have h := c.property
    simp [he,insertion] at h
  · exact ⟨x,rfl⟩

private def selected (d : (j : J) → Diagram copies (S j)) (c : ins d) := (has_copy d c).choose
omit [Fintype V] [Fintype J] in
private theorem chosen (d : (j : J) → Diagram copies (S j)) (c : ins d) :
    d c.val.1 c.val.2 = .inr (selected d c) := (has_copy d c).choose_spec

omit [Fintype V] in
private theorem cv_nonempty (d : (j : J) → Diagram copies (S j)) (c : ins d) :
    (copyVertices d c).Nonempty := by
  let e := c.val.2.val
  have hm : e ∈ copyEdges (d c.val.1 c.val.2) := by
    rw [chosen d c]; exact (mem_filter.mp (selected d c).2.property).2
  have hx := (ends_mem hm).1
  exact ⟨⟨e.val.1,selected_active d _ _ hx⟩, mem_filter.mpr ⟨mem_univ _,hx⟩⟩

omit [Fintype V] in
private theorem p_ends (d : (j : J) → Diagram copies (S j)) (c : ins d) {x y : active d}
    (hp : (pilot d c).Adj x y) : x ∈ copyVertices d c ∧ y ∈ copyVertices d c := by
  obtain ⟨p,hp,he|he⟩ := hp <;>
    rw [chosen d c] at hp <;>
    have hmem := ends_mem (Finset.mem_of_mem_erase hp) <;>
    rw [he] at hmem <;>
    simp only [copyVertices,mem_filter,mem_univ,true_and,chosen d c,copyEdges] <;>
    first | exact hmem | exact hmem.symm

omit [Fintype V] in
private theorem active_reach (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (hreach : ∀ (t : H) (K : Finset (Edge V)), K ∈ copies t → ∀ e ∈ K, ∀ x ∈ edgeVertices K,
      ∀ y ∈ edgeVertices K, (LowDegrees.patternGraph (K.erase e)).Reachable x y)
    (c : ins d) (x y : active d) (hx : x ∈ copyVertices d c) (hy : y ∈ copyVertices d c) :
    (pilot d c).Reachable x y := by
  let t := selected d c
  let e := c.val.2.val
  let K := t.2.val
  have he : e ∈ K := (mem_filter.mp t.2.property).2
  have hK : K ∈ copies t.1 := (mem_filter.mp t.2.property).1
  have hactive {z : V} (h : z ∈ edgeVertices K) : z ∈ active d :=
    selected_active d c.val.1 c.val.2 (by simpa only [chosen,copyEdges] using h)
  let G := LowDegrees.patternGraph (K.erase e)
  let phi : G →g pilot d c := ⟨name d, fun {u v} ha => by
    obtain ⟨p,hp,hxy|hxy⟩ := ha <;> have hm := ends_mem (mem_of_mem_erase hp) <;>
      rw [hxy] at hm
    · change (LowDegrees.patternGraph (pilots (d c.val.1 c.val.2))).Adj (name d u).val (name d v).val
      rw [name_val _ _ (hactive hm.1),name_val _ _ (hactive hm.2),chosen d c]
      exact ⟨p,hp,Or.inl hxy⟩
    · change (LowDegrees.patternGraph (pilots (d c.val.1 c.val.2))).Adj (name d u).val (name d v).val
      rw [name_val _ _ (hactive hm.2),name_val _ _ (hactive hm.1),chosen d c]
      exact ⟨p,hp,Or.inr hxy⟩⟩
  have hx' : x.val ∈ edgeVertices K := by
    simpa only [copyVertices,mem_filter,mem_univ,true_and,chosen d c,copyEdges] using hx
  have hy' : y.val ∈ edgeVertices K := by
    simpa only [copyVertices,mem_filter,mem_univ,true_and,chosen d c,copyEdges] using hy
  have h := (hreach t.1 K hK e he x.val hx' y.val hy').map phi
  change (pilot d c).Reachable (name d x.val) (name d y.val) at h
  simpa only [name,dif_pos x.property,dif_pos y.property] using h

omit [Fintype V] in
private theorem represents_unique {e f : Edge V} {x y : V}
    (h : e.val = (x,y) ∨ e.val = (y,x)) (k : f.val = (x,y) ∨ f.val = (y,x)) : e = f := by
  apply Subtype.ext
  have h₁ := e.property
  have h₂ := f.property
  rcases h with h|h <;> rcases k with k|k <;> rw [h] at h₁ ⊢ <;> rw [k] at h₂ ⊢ <;> grind

omit [Fintype V] in
private theorem canonical_pair {x y : V} (h : x ≠ y) :
    ∃ p : Edge V, p.val = (x,y) ∨ p.val = (y,x) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨_,h⟩,Or.inl rfl⟩
  · exact ⟨⟨_,h⟩,Or.inr rfl⟩

omit [Fintype V] in
private theorem even_across (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (even : ∀ p, Even (∑ j, RawExpansion.multiplicity (d j) p))
    (x y : active d) (hne : group d x ≠ group d y) :
    Even ((univ.filter (fun c : ins d => (pilot d c).Adj x y)).card) := by
  obtain ⟨p,hp⟩ := canonical_pair (show x.val ≠ y.val from fun h => hne (congrArg _ (Subtype.ext h)))
  have nbase (b : Root S) : b.2.val ≠ p := by
    intro he
    have hh (u : active d) (hv : u.val ∈ edgeVertices (S b.1)) : group d u = .inl b.1 :=
      group_base d disjoint b.1 ⟨u.val,hv⟩
    have hb := ends_mem b.2.property
    rw [he] at hb
    rcases hp with h|h <;> rw [h] at hb
    · exact hne ((hh x hb.1).trans (hh y hb.2).symm)
    · exact hne ((hh x hb.2).trans (hh y hb.1).symm)
  let count := fun b : Root S => if p ∈ pilots (d b.1 b.2) then 1 else 0
  have nx (b : Root S) (hc : count b ≠ 0) : insertion (d b.1 b.2) = true := by
    rcases hh : d b.1 b.2 with (_|_)|z
    · simp [count,hh,pilots] at hc
    · simp [count,hh,pilots,(nbase b).symm] at hc
    · rfl
  have ha (c : ins d) : (pilot d c).Adj x y ↔ p ∈ pilots (d c.val.1 c.val.2) := by
    constructor
    · rintro ⟨p',hh,h'⟩
      exact (represents_unique h' hp) ▸ hh
    · intro h; exact ⟨p,h,hp⟩
  have sumEq : (∑ j, RawExpansion.multiplicity (d j) p) = ∑ c : ins d, count c.val := by
    unfold RawExpansion.multiplicity
    calc
      _ = ∑ b : Root S, count b := (Fintype.sum_sigma count).symm
      _ = ∑ c : ins d, count c.val := by
        let pI := fun b : Root S => insertion (d b.1 b.2) = true
        change _ = ∑ c : {b // pI b}, count c.val
        rw [← Finset.sum_subtype (univ.filter pI) (fun _ => by simp) count]
        exact (Finset.sum_filter_of_ne fun b _ hb => nx b hb).symm
  have hh := even p
  rw [sumEq] at hh
  simpa [count, ← ha, Finset.sum_boole] using hh

abbrev ForestEdge (d : (j : J) → Diagram copies (S j)) :=
  Σ j, (ForcedForest.forest (forcedGraph d j)).edgeSet
def start (d : (j : J) → Diagram copies (S j)) (a : ForestEdge d) : active d :=
  baseName d a.1 (ForcedForest.tail (forcedGraph d a.1) a.2)
def finish (d : (j : J) → Diagram copies (S j)) (a : ForestEdge d) : active d :=
  baseName d a.1 (ForcedForest.head (forcedGraph d a.1) a.2)

private abbrev route (d : (j : J) → Diagram copies (S j)) :=
  Relation.EqvGen (fun u v => ∃ e, diagTail (copyVertices d) (start d) e = u ∧
    diagHead (copyVertices d) (finish d) e = v)

private def copyNode (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (j : J) (e : S j) : (active d) ⊕ (ins d) :=
  if h : insertion (d j e) = true then .inr ⟨⟨j,e⟩,h⟩ else .inl (name d e.val.val.1)

omit [Fintype V] in
private theorem forest_path (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (j : J) (e : S j) (he : d j e = .inl false) :
    route d (.inl (name d e.val.val.1)) (.inl (name d e.val.val.2)) := by
  let l := leftEnd S j e
  let r := rightEnd S j e
  have hne : l ≠ r := fun hh => e.val.property.ne (congrArg Subtype.val hh)
  have hforced : (forcedGraph d j).Adj l r := ⟨hne,e,by simp [he,forced],Or.inl ⟨rfl,rfl⟩⟩
  have hmap {x y : edgeVertices (S j)} (h : ForcedForest.Linked (forcedGraph d j) x y) :
      route d (.inl (baseName d j x)) (.inl (baseName d j y)) := by
    induction h with
    | rel a b he =>
      obtain ⟨ef,rfl,rfl⟩ := he
      exact .rel _ _ ⟨.inl ⟨j,ef⟩,rfl,rfl⟩
    | refl => exact .refl _
    | symm a b h ih => exact .symm _ _ ih
    | trans a b c h h' ih ih' => exact .trans _ _ _ ih ih'
  have hl : name d e.val.val.1 = baseName d j l := Subtype.ext (name_val _ _ (base_active d l.property))
  have hr : name d e.val.val.2 = baseName d j r := Subtype.ext (name_val _ _ (base_active d r.property))
  rw [hl,hr]
  exact hmap (ForcedForest.adj_linked _ hforced)

omit [Fintype V] in
private theorem star_path (d : (j : J) → Diagram copies (S j)) [Nonempty (active d)]
    (j : J) (e : S j) (z : copyType copies e.val) (hd : d j e = .inr z) (p : Edge V)
    (hp : p ∈ z.2.val) :
    route d (.inl (name d p.val.1)) (copyNode d j e) ∧
      route d (.inl (name d p.val.2)) (copyNode d j e) := by
  have hI : insertion (d j e) = true := by rw [hd]; rfl
  let c : ins d := ⟨⟨j,e⟩,hI⟩
  have hnode : copyNode d j e = .inr c := dif_pos hI
  rw [hnode]
  have step (x : V) (hx : x ∈ edgeVertices z.2.val) :
      route d (.inl (name d x)) (.inr c) := by
    have hmem : x ∈ edgeVertices (copyEdges (d j e)) := by simpa only [hd,copyEdges] using hx
    have hA := selected_active d j e hmem
    have hcv : name d x ∈ copyVertices d c := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (name d x).val ∈ edgeVertices (copyEdges (d j e))
      rw [name_val _ _ hA]
      exact hmem
    exact .rel _ _ ⟨.inr ⟨c, name d x, hcv⟩,rfl,rfl⟩
  exact ⟨step _ (ends_mem hp).1,step _ (ends_mem hp).2⟩

private theorem diagram_connected [Nonempty J] (d : (j : J) → Diagram copies (S j))
    [Nonempty (active d)] {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (f : (j : J) → X j → ℝ)
    (hn : cumulant (blockMoment f (fun j => RawExpansion.multiplicity (d j))) ≠ 0)
    (distinct : Function.Injective (fun z : Root S => z.2.val))
    (anchor : J → V) (baseConnected : ∀ (j : J) (e : S j), (equalGraph (fun _ : S j => true)
      (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable (anchor j) e.val.val.1) :
    Connected (diagTail (copyVertices d) (start d)) (diagHead (copyVertices d) (finish d)) := by
  apply actual_incidence_connected d f hn distinct _ _ (fun x => .inl (name d x))
    (copyNode d) anchor baseConnected (forest_path d) (star_path d)
  rintro (x|c)
  · have hname : name d x.val = x := Subtype.ext (name_val _ _ x.property)
    rcases mem_union.mp x.property with hb | hw
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp hj
      refine Or.inl ⟨j,⟨e,he⟩,?_⟩
      rw [← hname]
      rcases mem_insert.mp hx with h|h
      · exact Or.inl (congrArg (fun t => Sum.inl (name d t)) h)
      · exact Or.inr (congrArg (fun t => Sum.inl (name d t)) (mem_singleton.mp h))
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
      obtain ⟨e,_,hx⟩ := mem_biUnion.mp hj
      rcases he : d j e with a|z
      · simp [he] at hx
      · have hz : x.val ∈ edgeVertices z.2.val := by simpa [he] using hx
        obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp hz
        refine Or.inr ⟨j,e,z,he,Or.inr ⟨p,hp,?_⟩⟩
        rw [← hname]
        rcases mem_insert.mp hx' with h|h
        · exact Or.inl (congrArg (fun t => Sum.inl (name d t)) h)
        · exact Or.inr (congrArg (fun t => Sum.inl (name d t)) (mem_singleton.mp h))
  · refine Or.inr ⟨c.val.1,c.val.2,selected d c,chosen d c,Or.inl ?_⟩
    simp only [copyNode,dif_pos c.property]

omit [Fintype V] [Fintype J] in
private theorem roots_distinct
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k))) :
    Function.Injective (fun z : Root S => z.2.val) := by
  rintro ⟨j,e⟩ ⟨k,g⟩ he
  change e.val = g.val at he
  have ht : j = k := by
    by_contra hn
    exact Finset.disjoint_left.mp (disjoint j k hn) (ends_mem e.property).1
      (he ▸ (ends_mem g.property).1)
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext he)

omit [Fintype V] in
private theorem cost_total (d : (j : J) → Diagram copies (S j)) (order : H → ℕ)
    (horder : ∀ t K, K ∈ copies t → (edgeVertices K).card ≤ order t) :
    (∑ c : ins d, ((copyVertices d c).card-1)) ≤
      ∑ j, ∑ e : S j, choiceCost order (d j e) := by
  let cost := fun b : Root S => choiceCost order (d b.1 b.2)
  calc
    _ ≤ ∑ c : ins d, cost c.val := by
      apply Finset.sum_le_sum
      intro c _
      rw [cv_card]
      change (edgeVertices (copyEdges (d c.val.1 c.val.2))).card - 1 ≤
        choiceCost order (d c.val.1 c.val.2)
      rw [chosen d c]
      exact Nat.sub_le_sub_right (horder _ _ (mem_filter.mp (selected d c).2.property).1) 1
    _ ≤ ∑ b : Root S, cost b := by
      let test := fun b : Root S => insertion (d b.1 b.2) = true
      change (∑ c : {b // test b}, cost c.val) ≤ _
      rw [← Finset.sum_subtype (univ.filter test) (fun _ => by simp) cost]
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ = _ := Fintype.sum_sigma cost

/-- The incidence rank inequality for the actual labeled choice on every surviving diagram.
All graph nodes, forest edges, host--copy incidences, group labels and external vertices
are constructed here. The two catalogue hypotheses refer only to a single rooted copy. -/
theorem rank [Nonempty J] (d : (j : J) → Diagram copies (S j)) (order : H → ℕ)
    (horder : ∀ t K, K ∈ copies t → (edgeVertices K).card ≤ order t)
    (hreach : ∀ t K, K ∈ copies t → ∀ e ∈ K, ∀ x ∈ edgeVertices K, ∀ y ∈ edgeVertices K,
      (LowDegrees.patternGraph (K.erase e)).Reachable x y)
    (nonempty : ∀ j, (S j).Nonempty)
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (anchor : J → V) (baseConnected : ∀ (j : J) (e : S j), (equalGraph (fun _ : S j => true)
      (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable (anchor j) e.val.val.1)
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] (f : (j : J) → X j → ℝ)
    (hn : cumulant (blockMoment f (fun j => RawExpansion.multiplicity (d j))) ≠ 0) :
    (bases S).card + 2*(extra d).card + Fintype.card J ≤
      (∑ j, (forcedRank (forcedGraph d j) + ∑ e : S j, choiceCost order (d j e))) + 2 := by
  let j₀ := Classical.arbitrary J
  obtain ⟨e,he⟩ := nonempty j₀
  let v := baseName d j₀ (leftEnd S j₀ ⟨e,he⟩)
  let _ : Nonempty (active d) := ⟨v⟩
  have hc := diagram_connected d f hn (roots_distinct disjoint) anchor baseConnected
  have hf (a : ForestEdge d) : group d (start d a) = group d (finish d a) :=
    (group_base d disjoint a.1 _).trans (group_base d disjoint a.1 _).symm
  have bound := diagram_incidence_rank (copyVertices d) (start d) (finish d) (group d) (pilot d)
    v (group_surj d disjoint nonempty) (cv_nonempty d) hf (active_reach d hreach)
    (fun c _ _ => p_ends d c) (even_across d disjoint (even_of_cumulant_ne_zero f _ hn)) hc
  have hhosts : Fintype.card (active d) = (bases S).card + (extra d).card := by
    rw [Fintype.card_coe,active,Finset.card_union_of_disjoint]
    exact Finset.disjoint_sdiff
  have hg : Fintype.card (J ⊕ (extra d)) = Fintype.card J + (extra d).card := by simp
  have hR : Fintype.card (ForestEdge d) = ∑ j, forcedRank (forcedGraph d j) := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun j _ => ForcedForest.edge_type_card _)
  have hh := incidence_rank_substitution bound hhosts hg
  rw [hR] at hh
  rw [Finset.sum_add_distrib]
  exact hh.trans (by gcongr; exact cost_total d order horder)

/-- Specialization to the actual relabeled catalogue. Root-deletion connectivity is deduced
from even degrees of each connected template. The edge count bound uses the injective labeling. -/
theorem catalogue_rank {n r : ℕ} {S : J → Finset (Edge (Fin n))}
    (order : Fin r → ℕ) (pattern : (t : Fin r) → Finset (Edge (Fin (order t))))
    (conn : ∀ t, (LowDegrees.patternGraph (pattern t)).Connected)
    (euler : ∀ t x, Even (Switching.degree (GraphLaw.endpoints (pattern t)) x))
    [Nonempty J] (d : (j : J) → Diagram (MomentMap.families order pattern n) (S j))
    (nonempty : ∀ j, (S j).Nonempty)
    (disjoint : ∀ j k, j ≠ k → Disjoint (edgeVertices (S j)) (edgeVertices (S k)))
    (anchor : J → Fin n) (baseConnected : ∀ (j : J) (e : S j), (equalGraph (fun _ : S j => true)
      (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable (anchor j) e.val.val.1)
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] (f : (j : J) → X j → ℝ)
    (hn : cumulant (blockMoment f (fun j => RawExpansion.multiplicity (d j))) ≠ 0) :
    (bases S).card + 2*(extra d).card + Fintype.card J ≤
      (∑ j, (forcedRank (forcedGraph d j) + ∑ e : S j, choiceCost order (d j e))) + 2 :=
  rank d order (fun _ _ h => PatternCount.copy_vertices_bound order pattern h)
    (fun t _ h _ he _ hx _ hy => Bridges.actual_copy_reachable (pattern t) (conn t) (euler t)
      h he hx hy) nonempty disjoint anchor baseConnected f hn

end PlantedColoring.ActualDiagramRank
