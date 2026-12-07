import PlantedColoring.Components

/-! Number the vertices of a connected support, then identify its unique
catalogue row and transfer calibration to the actual labeled component. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.ComponentCatalogue
open Catalogue Components GraphLaw MomentMap LeadingPatterns LowDegrees
variable {n : ℕ}

/-- A vertex numbering on exactly the vertices incident to an edge. -/
def number (T : Finset (E n)) := (edgeVertices T).orderIsoOfFin rfl

def embedding (T : Finset (E n)) : Fin (edgeVertices T).card ↪ Fin n :=
  (number T).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

def template (T : Finset (E n)) : Finset (E (edgeVertices T).card) :=
  edgesOf ((core T).comap (number T))

private theorem ends {T : Finset (E n)} {e : E n} (he : e ∈ T) :
    e.val.1 ∈ edgeVertices T ∧ e.val.2 ∈ edgeVertices T :=
  ⟨Finset.mem_biUnion.mpr ⟨_,he,by simp⟩,Finset.mem_biUnion.mpr ⟨_,he,by simp⟩⟩

/-- The compression to the incident vertices gives the original graph back
through a single actual embedding. -/
theorem template_image (T : Finset (E n)) :
    (template T).image (relabel (embedding T)) = T := by
  ext e
  constructor
  · intro he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    have hh := (Finset.mem_filter.mp hg).2
    change (patternGraph T).Adj (embedding T g.val.1) (embedding T g.val.2) at hh
    apply (mem_iff_adj ..).mpr
    rcases Equivariance.relabel_endpoints (embedding T) g with h|h <;> rw [h]
    · exact hh
    · exact hh.symm
  · intro he
    obtain ⟨hu,hv⟩ := ends he
    let a := (number T).symm ⟨e.val.1,hu⟩
    let b := (number T).symm ⟨e.val.2,hv⟩
    have ha : embedding T a = e.val.1 := congrArg Subtype.val ((number T).apply_symm_apply _)
    have hb : embedding T b = e.val.2 := congrArg Subtype.val ((number T).apply_symm_apply _)
    have hab : a < b := by
      apply (number T).lt_iff_lt.mp
      change embedding T a < embedding T b
      rw [ha,hb]
      exact e.property
    let g : E (edgeVertices T).card := ⟨(a,b),hab⟩
    have hg : g ∈ template T := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (patternGraph T).Adj (embedding T a) (embedding T b)
      rw [ha,hb]
      exact (mem_iff_adj ..).mp he
    refine Finset.mem_image.mpr ⟨g,hg,?_⟩
    apply Subtype.ext
    simp [g,relabel,ha,hb,e.property]

private theorem support_contains {T : Finset (E n)} {a b : Fin n} (h : (patternGraph T).Adj a b) :
    a ∈ edgeVertices T ∧ b ∈ edgeVertices T := by
  obtain ⟨e,he,hh | hh⟩ := h
  · simpa [hh] using ends he
  · simpa [hh] using (ends he).symm

private theorem lift_path (T : Finset (E n)) {a b : Fin n} (p : (patternGraph T).Walk a b)
    (ha : a ∈ edgeVertices T) (hb : b ∈ edgeVertices T) :
    (core T).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons a b c h p ih =>
    have hmid := (support_contains h).2
    exact (show (core T).Adj ⟨a,ha⟩ ⟨b,hmid⟩ from h).reachable.trans (ih hmid hb)

private theorem core_connected (S : Finset (E n)) (i : Index S) : (core (part S i)).Connected where
  preconnected x y := by
    obtain ⟨p⟩ := connected_part S i x.property y.property
    exact lift_path _ p _ _
  nonempty := by
    obtain ⟨e,he⟩ := part_nonempty S i
    exact ⟨⟨e.val.1,(ends he).1⟩⟩

private theorem degree_inst {V : Type*} (G : SimpleGraph V) (x : V)
    (a b : Fintype (G.neighborSet x)) : @SimpleGraph.degree V G x a = @SimpleGraph.degree V G x b := by
  rw [Subsingleton.elim a b]

/-- A connected component of an even host graph becomes an eligible finite
catalogue template on precisely its incident vertex count. -/
theorem component_eligible (S : Finset (E n)) (i : Index S)
    (hall : ∀ x, Even (Switching.degree (endpoints S) x)) :
    Eligible (template (part S i)) := by
  let T := part S i
  let e := SimpleGraph.Iso.comap (number T).toEquiv (core T)
  have gn : patternGraph (template T) = (core T).comap (number T) := graph_edgesOf _
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hi := template_image T
    change template T = ∅ at h
    rw [h,Finset.image_empty] at hi
    exact (part_nonempty S i).ne_empty hi.symm
  · rw [gn]
    exact e.connected_iff.mpr (core_connected S i)
  · intro a
    rw [gn]
    apply (e.degree_eq a) ▸ (show Even ((core T).degree (e a)) from ?_)
    have hs : (patternGraph T).support ⊆ (edgeVertices T : Set (Fin n)) := by
      intro x hx
      obtain ⟨y,hy⟩ := (SimpleGraph.mem_support _).mp hx
      exact (support_contains hy).1
    have hi := SimpleGraph.degree_induce_of_support_subset hs (e a)
    have hd : (core T).degree (e a) = Switching.degree (endpoints T) (e a).val := by
      exact (degree_inst _ _ _ _).trans (hi.trans (Bridges.degree_eq_graph_degree T _).symm)
    exact hd ▸ even_part S i hall (e a).val

theorem small_component_copy {cutoff : ℕ} (S : Finset (E n)) (i : Index S)
    (hall : ∀ x, Even (Switching.degree (endpoints S) x))
    (hsize : (edgeVertices (part S i)).card ≤ cutoff) :
    ∃ t : Fin (size cutoff), part S i ∈ copies n (templates cutoff t) := by
  let T := part S i
  obtain ⟨c,hc⟩ := in_catalogue hsize ⟨template T,component_eligible S i hall⟩
  let a : ListOfTypes cutoff := ⟨⟨(edgeVertices T).card,Nat.lt_succ_of_le hsize⟩,c⟩
  let t := (ordered cutoff).symm a
  refine ⟨t,?_⟩
  have hcopy : T ∈ copies n (representative a) := by
    have hh := Equivariance.image_copy hc (embedding T)
    rw [template_image] at hh
    exact hh
  change T ∈ copies n (representative ((ordered cutoff) ((ordered cutoff).symm a)))
  rw [(ordered cutoff).apply_symm_apply]
  exact hcopy

/-- Vanishing calibrated row moments hold on the actual small component. -/
theorem small_component_zero_of_rows {cutoff q : ℕ} (hn : cutoff ≤ n)
    (β : Fin (size cutoff) → ℝ)
    (hrows : ∀ t, clippedMoment (orders cutoff) (templates cutoff) (q := q) (sample cutoff n t) β = 0)
    (S : Finset (E n)) (i : Index S) (hall : ∀ x, Even (Switching.degree (endpoints S) x))
    (hsize : (edgeVertices (part S i)).card ≤ cutoff) :
    clippedMoment (orders cutoff) (templates cutoff) (q := q) (part S i) β = 0 := by
  obtain ⟨t,ht⟩ := small_component_copy S i hall hsize
  exact (Equivariance.clippedMoment_of_copies (orders cutoff) (templates cutoff) q β
    (sample_copy hn t) ht).trans (hrows t)

theorem small_component_zero {cutoff q : ℕ} [NeZero q] (hn : cutoff ≤ n)
    (β : Fin (size cutoff) → ℝ)
    (hzero : normalized (orders cutoff) (templates cutoff) q (sample cutoff n) β = 0)
    (S : Finset (E n)) (i : Index S) (hall : ∀ x, Even (Switching.degree (endpoints S) x))
    (hsize : (edgeVertices (part S i)).card ≤ cutoff) :
    clippedMoment (orders cutoff) (templates cutoff) (q := q) (part S i) β = 0 := by
  apply small_component_zero_of_rows hn β _ S i hall hsize
  intro t
  have h : (q:ℝ)^(orders cutoff t-1) *
    clippedMoment (orders cutoff) (templates cutoff) (q := q) (sample cutoff n t) β = 0 :=
    congrFun hzero t
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))

end PlantedColoring.ComponentCatalogue
