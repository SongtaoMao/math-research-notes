import PlantedColoring.Equivariance

import PlantedColoring.LeadingPatterns

/-! Comparing the two degree conventions and deleting one edge from an
even graph. The parity argument uses the cut defined by reachability after
deleting the edge, so it is valid even for a disconnected original graph. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.Bridges
open PlantedColoring GraphLaw Fourier LowDegrees
variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
private theorem endpoints_unique {e f : Edge V} {a b : V}
    (h : e.val = (a,b) ∨ e.val = (b,a)) (h' : f.val = (a,b) ∨ f.val = (b,a)) : e = f := by
  have he := e.property
  have hf := f.property
  apply Subtype.ext
  rcases h with h|h <;> rcases h' with h'|h' <;> rw [h] at he <;> rw [h'] at hf <;> grind

omit [Fintype V] in
/-- Counting edge ends on the list of canonical ordered pairs gives exactly
the degree of the usual simple graph, including at isolated vertices. -/
theorem degree_eq_graph_degree (S : Finset (Edge V)) (x : V)
    [Fintype ((patternGraph S).neighborSet x)] :
    Switching.degree (endpoints S) x = (patternGraph S).degree x := by
  classical
  rw [degree_count, ← SimpleGraph.card_neighborFinset_eq_degree]
  let other := fun e : Edge V => if x = e.val.1 then e.val.2 else e.val.1
  have hends (e : Edge V) (h : x = e.val.1 ∨ x = e.val.2) :
      e.val = (x,other e) ∨ e.val = (other e,x) := by
    rcases h with h|h
    · exact Or.inl (Prod.ext h.symm (by simp [other,h]))
    · have hne : x ≠ e.val.1 := h ▸ e.property.ne.symm
      exact Or.inr (Prod.ext (by simp [other,hne]) h.symm)
  apply Finset.card_bij (fun e _ => other e)
  · intro e he
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp he
    exact ((patternGraph S).mem_neighborFinset x _).mpr ⟨e,hs,hends e hi⟩
  · intro e he f hf h
    have h1 := hends e (Finset.mem_filter.mp he).2
    have h2 := hends f (Finset.mem_filter.mp hf).2
    change other e = other f at h
    rw [h] at h1
    exact endpoints_unique h1 h2
  · intro w hw
    obtain ⟨e,he,h|h⟩ := ((patternGraph S).mem_neighborFinset x w).mp hw
    · exact ⟨e,Finset.mem_filter.mpr ⟨he,Or.inl (congrArg Prod.fst h).symm⟩,by simp [other,h]⟩
    · have hx : x ≠ w := by have hh := e.property; rw [h] at hh; exact hh.ne.symm
      exact ⟨e,Finset.mem_filter.mpr ⟨he,Or.inr (congrArg Prod.snd h).symm⟩,by simp [other,h,hx]⟩

omit [Fintype V] in
private theorem factor_edges (σ : V → Bool) (S : Finset (Edge V)) :
    Switching.factor σ (endpoints S) = ∏ e ∈ S, sign (σ e.val.1)*sign (σ e.val.2) := by
  unfold Switching.factor endpoints
  simp [List.map_map,Finset.prod_map_toList]

private theorem even_factor (σ : V → Bool) (S : Finset (Edge V))
    (hall : ∀ x, Even (Switching.degree (endpoints S) x)) : Switching.factor σ (endpoints S) = 1 := by
  rw [Switching.factor_by_vertex]
  apply Finset.prod_eq_one
  intro x _
  cases σ x <;> simp [sign, (hall x).neg_one_pow]

/-- No edge of any even-degree graph separates its two endpoints on deletion. -/
theorem endpoints_reachable_after_erase (S : Finset (Edge V)) (e : Edge V) (he : e ∈ S)
    (hall : ∀ x, Even (Switching.degree (endpoints S) x)) :
    (patternGraph (S.erase e)).Reachable e.val.1 e.val.2 := by
  classical
  let H := patternGraph (S.erase e)
  by_contra hnot
  let σ := fun x => decide (H.Reachable e.val.1 x)
  let f := fun g : Edge V => sign (σ g.val.1) * sign (σ g.val.2)
  have hroot : f e = -1 := by
    change ¬ H.Reachable e.val.1 e.val.2 at hnot
    simp [f,σ,hnot,sign]
  have hrem : ∏ g ∈ S.erase e, f g = 1 := by
    apply Finset.prod_eq_one
    intro g hg
    have ha : H.Adj g.val.1 g.val.2 := ⟨g,hg,Or.inl rfl⟩
    have hi : H.Reachable e.val.1 g.val.1 ↔ H.Reachable e.val.1 g.val.2 :=
      ⟨fun h => h.trans ha.reachable,fun h => h.trans ha.symm.reachable⟩
    have hs : σ g.val.1 = σ g.val.2 := by simp [σ,hi]
    dsimp only [f]
    rw [hs]
    cases σ g.val.2 <;> norm_num [sign]
  have hprod : ∏ g ∈ S, f g = 1 := (factor_edges σ S).symm.trans (even_factor σ S hall)
  have hz := Finset.prod_erase_mul S f he
  rw [hrem,hroot,hprod] at hz
  norm_num at hz

/-- Deleting one edge preserves every reachability relation in an even
graph. A walk in the original graph can route around the missing edge. -/
theorem reachable_after_erase (S : Finset (Edge V)) (e : Edge V)
    (hall : ∀ x, Even (Switching.degree (endpoints S) x)) {a b : V}
    (hab : (patternGraph S).Reachable a b) : (patternGraph (S.erase e)).Reachable a b := by
  classical
  let H := patternGraph (S.erase e)
  have step {x y : V} (ha : (patternGraph S).Adj x y) : H.Reachable x y := by
    obtain ⟨g,hg,hgxy⟩ := ha
    by_cases h : g = e
    · subst g
      have hroot := endpoints_reachable_after_erase S e hg hall
      rcases hgxy with hh|hh <;> rw [hh] at hroot
      · exact hroot
      · exact hroot.symm
    · exact (show H.Adj x y from ⟨g,Finset.mem_erase.mpr ⟨h,hg⟩,hgxy⟩).reachable
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (step h).trans ih

theorem connected_after_erase (S : Finset (Edge V)) (e : Edge V)
    (hc : (patternGraph S).Connected) (hall : ∀ x, Even (Switching.degree (endpoints S) x)) :
    (patternGraph (S.erase e)).Connected where
  preconnected x y := reachable_after_erase S e hall (hc.preconnected x y)
  nonempty := hc.nonempty


open PlantedColoring.MomentMap PlantedColoring.Equivariance

/-- Relabeling a template by an injective vertex map transports walks to
the copy inside the larger host. Vertices outside the image are allowed. -/
def copyHom {n v : ℕ} (f : Fin v ↪ Fin n) (S : Finset (Edge (Fin v))) :
    patternGraph S →g patternGraph (S.image (relabel f)) where
  toFun := f
  map_rel' := by
    intro a b h
    obtain ⟨e,he,ha | ha⟩ := h
    · exact ⟨relabel f e,Finset.mem_image_of_mem _ he,by simpa [ha] using relabel_endpoints f e⟩
    · exact ⟨relabel f e,Finset.mem_image_of_mem _ he,by simpa [ha] using (relabel_endpoints f e).symm⟩

/-- For any root of a particular isomorphic copy, its pilot edges still
connect all images of template vertices. This is the form used for the
within-copy paths in the incidence argument. -/
theorem copy_reachable_after_erase {n v : ℕ} (f : Fin v ↪ Fin n)
    (S : Finset (Edge (Fin v))) (hc : (patternGraph S).Connected)
    (hall : ∀ x, Even (Switching.degree (endpoints S) x))
    (e : Edge (Fin n)) (he : e ∈ S.image (relabel f)) (a b : Fin v) :
    (patternGraph ((S.image (relabel f)).erase e)).Reachable (f a) (f b) := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
  rw [← Finset.image_erase (relabel_injective f)]
  exact ((connected_after_erase S g hc hall).preconnected a b).map (copyHom f _)


/-- Root-deleted connectivity stated entirely on a concrete copy K, without
requiring the caller to choose an embedding or preimages of its vertices. -/
theorem actual_copy_reachable {n v : ℕ} (S : Finset (Edge (Fin v)))
    (hc : (patternGraph S).Connected) (hall : ∀ x, Even (Switching.degree (endpoints S) x))
    {K : Finset (Edge (Fin n))} (hK : K ∈ copies n S) {e : Edge (Fin n)} (he : e ∈ K)
    {x y : Fin n} (hx : x ∈ LeadingPatterns.edgeVertices K) (hy : y ∈ LeadingPatterns.edgeVertices K) :
    (patternGraph (K.erase e)).Reachable x y := by
  obtain ⟨f,rfl⟩ := (mem_copies _ _).mp hK
  have source (a : Fin n) (ha : a ∈ LeadingPatterns.edgeVertices (S.image (relabel f))) :
      ∃ b, f b = a := by
    obtain ⟨g,hg,hit⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hg
    rcases relabel_endpoints f h with he|he <;> rw [he] at hit <;>
      rcases Finset.mem_insert.mp hit with h1|h2
    · exact ⟨_,h1.symm⟩
    · exact ⟨_,(Finset.mem_singleton.mp h2).symm⟩
    · exact ⟨_,h1.symm⟩
    · exact ⟨_,(Finset.mem_singleton.mp h2).symm⟩
  obtain ⟨a,rfl⟩ := source _ hx
  obtain ⟨b,rfl⟩ := source _ hy
  exact copy_reachable_after_erase f S hc hall e he a b

end PlantedColoring.Bridges
