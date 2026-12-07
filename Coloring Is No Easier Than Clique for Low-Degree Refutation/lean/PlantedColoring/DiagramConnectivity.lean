import PlantedColoring.CumulantIndependence

import PlantedColoring.RawExpansion

import PlantedColoring.LowDegrees

/-! Connectivity of the actual labeled root choices, including the lone single-pilot case. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.DiagramConnectivity
open PlantedColoring.DiagramMoments PlantedColoring.RawExpansion
open PlantedColoring.CumulantIndependence PlantedColoring.Incidence
open PlantedColoring.GraphLaw (Edge)
variable {V J H : Type*} [LinearOrder V] [Fintype V] [Fintype J]
  {S : J → Finset (Edge V)} {copies : Copies V H}

abbrev Root (S : J → Finset (Edge V)) := Σ j, S j

private abbrev step {A E : Type*} (tail head : E → A) :=
  Relation.EqvGen (fun u v => ∃ e, tail e = u ∧ head e = v)

omit [Fintype V] in
/-- A single pilot can contribute only once among distinct base roots. If its total multiplicity
is even, a rooted insertion must contain a second occurrence of that very pilot edge. -/
theorem matching_insertion (d : (j : J) → Diagram copies (S j))
    (distinct : Function.Injective (fun z : Root S => z.2.val))
    (ev : ∀ p, Even (∑ j, multiplicity (d j) p)) (j : J) (e : S j)
    (hs : d j e = .inl true) :
    ∃ (j' : J) (e' : S j') (x : Σ t, {K // K ∈ (copies t).filter (e'.val ∈ ·)}),
      d j' e' = .inr x ∧ e.val ∈ x.2.1.erase e'.val := by
  by_contra! none
  have one (z : Root S) : (if e.val ∈ pilots (d z.1 z.2) then 1 else 0 : ℕ) =
      if z = ⟨j,e⟩ then 1 else 0 := by
    by_cases hz : z = ⟨j,e⟩
    · subst z; simp [hs,pilots]
    · have hne : e.val ≠ z.2.val := fun h => hz (distinct h.symm)
      rw [if_neg hz]
      rcases hc : d z.1 z.2 with (a|b)|x
      · simp [pilots]
      · simp [pilots,hne]
      · simp [pilots, none z.1 z.2 x hc]
  have htot : (∑ j, multiplicity (d j) e.val) = 1 := by
    unfold RawExpansion.multiplicity
    rw [← Fintype.sum_sigma (fun (z : Root S) => if e.val ∈ pilots (d z.1 z.2) then 1 else 0)]
    simp_rw [one]
    simp
  have hp := ev e.val
  rw [htot] at hp
  exact (by decide : ¬ Even (1 : ℕ)) hp

omit [Fintype V] in
/-- The all-true root graph is the ordinary graph of the original edge set. -/
theorem equalGraph_true_eq_patternGraph (F : Finset (Edge V)) :
    equalGraph (fun _ : F => true) (fun e => e.val.val.1) (fun e => e.val.val.2) =
      PlantedColoring.LowDegrees.patternGraph F := by
  ext u v
  constructor
  · rintro ⟨_,e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e.val,e.property,Or.inl rfl⟩
    · exact ⟨e.val,e.property,Or.inr rfl⟩
  · intro h
    have huv := h.ne
    obtain ⟨e,he,h|h⟩ := h
    · exact ⟨huv,⟨e,he⟩,rfl,Or.inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩⟩
    · exact ⟨huv,⟨e,he⟩,rfl,Or.inr ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩⟩

/-- Every side of each selected rooted insertion has a host-to-copy incidence. -/
abbrev copyType (copies : Copies V H) (e : Edge V) := Σ t, {K // K ∈ (copies t).filter (e ∈ ·)}

variable {A E : Type*} {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- The incidence graph is connected for every surviving actual choice of edge terms.
The local data are the edge-disjoint roots, connected original base components,
the forest paths of forced edges, and the two host incidences of every edge of every
selected copy. Coverage excludes vertices outside the diagram's support. -/
theorem actual_incidence_connected [Nonempty J]
    (d : (j : J) → Diagram copies (S j)) (f : (j : J) → X j → ℝ)
    (hn : cumulant (blockMoment f (fun j => multiplicity (d j))) ≠ 0)
    (distinct : Function.Injective (fun z : Root S => z.2.val))
    (tail head : E → A) (host : V → A) (node : (j : J) → S j → A)
    (anchor : J → V)
    (baseConnected : ∀ (j : J) (e : S j), (equalGraph (fun _ : S j => true)
      (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable (anchor j) e.val.val.1)
    (forcedPath : ∀ j (e : S j), d j e = .inl false →
      step tail head (host e.val.val.1) (host e.val.val.2))
    (inc : ∀ j (e : S j) (x : copyType copies e.val), d j e = .inr x →
      ∀ p ∈ x.2.1, step tail head (host p.val.1) (node j e) ∧
                  step tail head (host p.val.2) (node j e))
    (cover : ∀ z : A, (∃ (j : J) (e : S j), z = host e.val.val.1 ∨ z = host e.val.val.2) ∨
      ∃ (j : J) (e : S j) (x : copyType copies e.val), d j e = .inr x ∧
        (z = node j e ∨ ∃ p ∈ x.2.1, z = host p.val.1 ∨ z = host p.val.2)) :
    Connected tail head := by
  let rel := step tail head
  have tr {a b c : A} (x : rel a b) (y : rel b c) : rel a c := .trans _ _ _ x y
  have sy {a b : A} (x : rel a b) : rel b a := .symm _ _ x
  have rootMem {j : J} {e : S j} (x : copyType copies e.val) : e.val ∈ x.2.1 :=
    (Finset.mem_filter.mp x.2.property).2
  have even := even_of_cumulant_ne_zero f (fun j => multiplicity (d j)) hn
  have endpath (j : J) (e : S j) : rel (host e.val.val.1) (host e.val.val.2) := by
    rcases he : d j e with (_|_)|x
    · exact forcedPath j e he
    · obtain ⟨k,g,x,hx,hp⟩ := matching_insertion d distinct even j e he
      obtain ⟨h₁,h₂⟩ := inc k g x hx e.val (Finset.mem_of_mem_erase hp)
      exact tr h₁ (sy h₂)
    · obtain ⟨h₁,h₂⟩ := inc j e x he e.val (rootMem x)
      exact tr h₁ (sy h₂)
  have basepath (j : J) (e : S j) : rel (host (anchor j)) (host e.val.val.1) := by
    obtain ⟨p⟩ := baseConnected j e
    have walk {u v : V} (w : (equalGraph (fun _ : S j => true) (fun e => e.val.val.1)
        (fun e => e.val.val.2)).Walk u v) : rel (host u) (host v) := by
      induction w with
      | nil => exact .refl _
      | cons a _ ih =>
        obtain ⟨_,g,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := a
        · exact tr (endpath j g) ih
        · exact tr (sy (endpath j g)) ih
    exact walk p
  have toNode (j : J) (e : S j) (x : copyType copies e.val) (h : d j e = .inr x) :
      rel (host (anchor j)) (node j e) := tr (basepath j e) (inc j e x h e.val (rootMem x)).1
  apply incidence_connected_of_support tail head (fun j => host (anchor j)) (fun p : Edge V => host p.val.1)
    f (fun j => multiplicity (d j)) hn
  · intro j p h
    have hh : ∃ e : S j, p ∈ pilots (d j e) := by
      by_contra! hn'
      exact h (by simp [RawExpansion.multiplicity, hn'])
    obtain ⟨e,he⟩ := hh
    rcases hde : d j e with (_|_)|x
    · simp [hde,pilots] at he
    · have hp : p = e.val := by simpa [hde,pilots] using he
      rw [hp]; exact basepath j e
    · have hp : p ∈ x.2.1 := Finset.mem_of_mem_erase (by simpa [hde,pilots] using he)
      exact tr (toNode j e x hde) (sy (inc j e x hde p hp).1)
  · intro z
    rcases cover z with ⟨j,e,h|h⟩ | ⟨j,e,x,hx,h|⟨p,hp,h|h⟩⟩
    · exact ⟨j,h ▸ basepath j e⟩
    · exact ⟨j,h ▸ tr (basepath j e) (endpath j e)⟩
    · exact ⟨j,h ▸ toNode j e x hx⟩
    · exact ⟨j,h ▸ tr (toNode j e x hx) (sy (inc j e x hx p hp).1)⟩
    · exact ⟨j,h ▸ tr (toNode j e x hx) (sy (inc j e x hx p hp).2)⟩

end PlantedColoring.DiagramConnectivity
