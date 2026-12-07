import PlantedColoring.Bridges

import PlantedColoring.LowDegrees

import PlantedColoring.Equivariance

import PlantedColoring.LeadingPatterns

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma

/-! The finite list of small connected graphs used for calibration. The
quotient has one parameter per isomorphism class, even for graphs with
automorphisms. -/
noncomputable section
open scoped Classical
namespace PlantedColoring.Catalogue
open GraphLaw LowDegrees

def Eligible {v : ℕ} (S : Finset (Edge (Fin v))) : Prop :=
  S.Nonempty ∧ (patternGraph S).Connected ∧ ∀ i, Even ((patternGraph S).degree i)

abbrev Pattern (v : ℕ) := {S : Finset (Edge (Fin v)) // Eligible S}

def isomorphism (v : ℕ) : Setoid (Pattern v) where
  r S T := Nonempty (patternGraph S.val ≃g patternGraph T.val)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
    fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev Types (v : ℕ) := Quotient (isomorphism v)
abbrev ListOfTypes (cutoff : ℕ) := (v : Fin (cutoff+1)) × Types v

instance (v : ℕ) : Fintype (Types v) := Fintype.ofFinite _
instance (cutoff : ℕ) : Fintype (ListOfTypes cutoff) := Sigma.instFintype

def order {cutoff : ℕ} (i : ListOfTypes cutoff) : ℕ := i.1

def representative {cutoff : ℕ} (i : ListOfTypes cutoff) : Finset (Edge (Fin (order i))) :=
  i.2.out.val

theorem eligible_rep {cutoff : ℕ} (i : ListOfTypes cutoff) :
    Eligible (representative i) := i.2.out.property

theorem represented {v cutoff : ℕ} (hv : v ≤ cutoff) (S : Pattern v) :
    ∃ c : Types v, Nonempty (patternGraph S.val ≃g patternGraph (representative
      (cutoff := cutoff) ⟨⟨v,by omega⟩,c⟩)) := by
  refine ⟨Quotient.mk (isomorphism v) S, ?_⟩
  let c := Quotient.mk (isomorphism v) S
  exact (Quotient.exact (s := isomorphism v) ((Quotient.out_eq c).symm) : (isomorphism v).r S c.out)

theorem unique_type {v : ℕ} (c d : Types v)
    (h : Nonempty (patternGraph c.out.val ≃g patternGraph d.out.val)) : c = d := by
  exact (Quotient.out_eq c).symm.trans ((Quotient.sound h).trans (Quotient.out_eq d))

open MomentMap Equivariance LeadingPatterns

private def key {cutoff : ℕ} (i : ListOfTypes cutoff) :
    Lex (ℕ × Fin (Fintype.card (ListOfTypes cutoff))) :=
  toLex (order i,Fintype.equivFin _ i)

private instance (cutoff : ℕ) : LinearOrder (ListOfTypes cutoff) :=
  LinearOrder.lift' key (by
    intro a b h
    exact (Fintype.equivFin _).injective (congrArg (fun x => (ofLex x).2) h))

/-- Increasing enumeration, with arbitrary tie breaking among equal orders. -/
def ordered (cutoff : ℕ) := Fintype.orderIsoFinOfCardEq (ListOfTypes cutoff) rfl

theorem increasing (cutoff : ℕ) : Monotone (fun i => order (ordered cutoff i)) := by
  intro i j hij
  exact Prod.Lex.monotone_fst (key _) (key _) ((ordered cutoff).monotone hij)

theorem spans {cutoff : ℕ} (i : ListOfTypes cutoff) (u : Fin (order i)) :
    u ∈ edgeVertices (representative i) := by
  have h := eligible_rep i
  obtain ⟨e,he⟩ := h.1
  let : Nontrivial (Fin (order i)) := ⟨⟨e.val.1,e.val.2,e.property.ne⟩⟩
  obtain ⟨z,f,hf,hu | hu⟩ := h.2.1.preconnected.exists_adj_of_nontrivial u
  · exact Finset.mem_biUnion.mpr ⟨f,hf,by simp [hu]⟩
  · exact Finset.mem_biUnion.mpr ⟨f,hf,by simp [hu]⟩

theorem mem_iff_adj {v : ℕ} (S : Finset (Edge (Fin v))) (e : Edge (Fin v)) :
    e ∈ S ↔ (patternGraph S).Adj e.val.1 e.val.2 := by
  constructor
  · intro he
    exact ⟨e,he,Or.inl rfl⟩
  · rintro ⟨f,hf,hh | hh⟩
    · exact (Subtype.ext hh : f=e) ▸ hf
    · have hlt := f.property
      rw [hh] at hlt
      exact (lt_asymm e.property hlt).elim

/-- Graph isomorphisms in the quotient relabel precisely the edge sets used
in the actual insertion law. -/
theorem iso_image {v : ℕ} {S T : Finset (Edge (Fin v))}
    (f : patternGraph S ≃g patternGraph T) :
    S.image (relabel f.toEquiv.toEmbedding) = T := by
  have send {A B : Finset (Edge (Fin v))} (g : patternGraph A ≃g patternGraph B)
      (e : Edge (Fin v)) (he : e ∈ A) : relabel g.toEquiv.toEmbedding e ∈ B := by
    apply (mem_iff_adj ..).mpr
    have hadj := g.map_rel_iff.mpr ((mem_iff_adj ..).mp he)
    rcases relabel_endpoints g.toEquiv.toEmbedding e with h | h
    · rw [h]; exact hadj
    · rw [h]; exact hadj.symm
  ext e
  constructor
  · rintro he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
    exact send f s hs
  · intro he
    refine Finset.mem_image.mpr ⟨_,send f.symm _ he,?_⟩
    exact (edgePerm f.toEquiv).apply_symm_apply e

/-- Every eligible graph is a labeled copy of the representative for its unique type. -/
theorem in_catalogue {v cutoff : ℕ} (hv : v ≤ cutoff) (S : Pattern v) :
    ∃ c : Types v, S.val ∈ copies v (representative (cutoff := cutoff) ⟨⟨v,by omega⟩,c⟩) := by
  obtain ⟨c,⟨f⟩⟩ := represented hv S
  exact ⟨c,(mem_copies ..).mpr ⟨f.symm.toEquiv.toEmbedding,iso_image f.symm⟩⟩

def core {n : ℕ} (T : Finset (Edge (Fin n))) :=
  (patternGraph T).induce (edgeVertices T : Set (Fin n))

theorem vertices_image {v n : ℕ} (f : Fin v ↪ Fin n) (S : Finset (Edge (Fin v))) :
    edgeVertices (S.image (relabel f)) = (edgeVertices S).image f := by
  unfold edgeVertices
  rw [Finset.image_biUnion, Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro e _
  rcases relabel_endpoints f e with h | h <;> simp [h, Finset.pair_comm]

private def numberCopy {v n : ℕ} (f : Fin v ↪ Fin n) (S : Finset (Edge (Fin v)))
    (hs : ∀ x, x ∈ edgeVertices S) : Fin v ≃ ↥(edgeVertices (S.image (relabel f))) :=
  Equiv.ofBijective (fun x => (⟨f x,by rw [vertices_image]; exact Finset.mem_image_of_mem _ (hs x)⟩ :
    edgeVertices (S.image (relabel f)))) ⟨fun _ _ h => f.injective (congrArg Subtype.val h),by
      rintro ⟨y,hy⟩
      rw [vertices_image] at hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x,rfl⟩⟩

theorem copy_iso {v n : ℕ} (S : Finset (Edge (Fin v))) (hs : ∀ x, x ∈ edgeVertices S)
    (T : Finset (Edge (Fin n))) (hT : T ∈ copies n S) : Nonempty (patternGraph S ≃g core T) := by
  obtain ⟨f,rfl⟩ := (mem_copies ..).mp hT
  refine ⟨{toEquiv := numberCopy f S hs, map_rel_iff' := ?_}⟩
  intro x y
  change (patternGraph (S.image (relabel f))).Adj (f x) (f y) ↔ (patternGraph S).Adj x y
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    refine ⟨t,ht,?_⟩
    have ends := relabel_endpoints f t
    have inj := f.injective
    rcases ends with hh | hh <;> rcases h with hh' | hh' <;> rw [hh] at hh' <;>
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh' <;> simp only [inj.eq_iff] at h₁ h₂ <;>
      simp [← h₁,← h₂]
  · exact (Bridges.copyHom f S).map_adj

theorem unique_copy_type {cutoff n : ℕ} {i j : ListOfTypes cutoff} {T : Finset (Edge (Fin n))}
    (hi : T ∈ copies n (representative i)) (hj : T ∈ copies n (representative j)) : i = j := by
  obtain ⟨f⟩ := copy_iso _ (spans i) T hi
  obtain ⟨g⟩ := copy_iso _ (spans j) T hj
  let h := f.trans g.symm
  have ho : order i = order j := by simpa using Fintype.card_congr h.toEquiv
  rcases i with ⟨⟨u,hu⟩,a⟩
  rcases j with ⟨⟨v,hv⟩,b⟩
  change u = v at ho
  subst v
  have hab : a = b := unique_type _ _ ⟨h⟩
  subst b
  rfl

abbrev size (cutoff : ℕ) := Fintype.card (ListOfTypes cutoff)

def orders (cutoff : ℕ) (i : Fin (size cutoff)) : ℕ := order (ordered cutoff i)

def templates (cutoff : ℕ) (i : Fin (size cutoff)) : Finset (Edge (Fin (orders cutoff i))) :=
  representative (ordered cutoff i)

theorem order_bounds (cutoff : ℕ) (i : Fin (size cutoff)) : 2 ≤ orders cutoff i ∧ orders cutoff i ≤ cutoff := by
  have h := (eligible_rep (ordered cutoff i)).1
  obtain ⟨e,he⟩ := h
  have h1 := e.val.1.isLt
  have h2 := e.val.2.isLt
  have he' : e.val.1.val < e.val.2.val := e.property
  exact ⟨by unfold orders; omega, Nat.le_of_lt_succ (ordered cutoff i).1.isLt⟩

theorem edge_bound (cutoff : ℕ) (i : Fin (size cutoff)) :
    (templates cutoff i).card ≤ cutoff^2 := by
  let v := orders cutoff i
  have h := Fintype.card_le_of_injective (fun e : Edge (Fin v) => e.val) Subtype.val_injective
  have h' : Fintype.card (Edge (Fin v)) ≤ v^2 := by simpa [Fintype.card_prod,sq] using h
  exact (Finset.card_le_univ _).trans (h'.trans (Nat.pow_le_pow_left (order_bounds cutoff i).2 _))

def sample (cutoff n : ℕ) (i : Fin (size cutoff)) : Finset (Edge (Fin n)) :=
  if h : orders cutoff i ≤ n then (templates cutoff i).image (relabel (Fin.castLEEmb h)) else ∅

theorem sample_copy {cutoff n : ℕ} (hn : cutoff ≤ n) (i : Fin (size cutoff)) :
    sample cutoff n i ∈ copies n (templates cutoff i) := by
  let h := (order_bounds cutoff i).2.trans hn
  exact (mem_copies ..).mpr ⟨Fin.castLEEmb h,by simp [sample,h]⟩

theorem sample_card {cutoff n : ℕ} (hn : cutoff ≤ n) (i : Fin (size cutoff)) :
    (sample cutoff n i).card = (templates cutoff i).card := by
  have h := (order_bounds cutoff i).2.trans hn
  simp only [sample,dif_pos h]
  exact Finset.card_image_of_injective _ (relabel_injective _)

theorem sample_unique {cutoff n : ℕ} (hn : cutoff ≤ n) (i t : Fin (size cutoff)) :
    sample cutoff n i ∈ copies n (templates cutoff t) ↔ t=i := by
  constructor
  · intro h
    exact (ordered cutoff).injective (unique_copy_type h (sample_copy hn i))
  · rintro rfl; exact sample_copy hn _

end PlantedColoring.Catalogue
