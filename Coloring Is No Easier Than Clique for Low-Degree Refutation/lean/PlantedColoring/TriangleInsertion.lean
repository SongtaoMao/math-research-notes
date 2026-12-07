import PlantedColoring.Equivariance

/-! The triangle insertion as a sum over precisely one third vertex per copy. -/
noncomputable section
open Finset
open scoped BigOperators
namespace PlantedColoring.TriangleInsertion
open GraphLaw MomentMap Fourier Equivariance

variable {n : ℕ}
abbrev E (n : ℕ) := Edge (Fin n)

/-- Canonically order two distinct vertices for lookup in the pilot field. -/
def pair (a b : Fin n) (h : a ≠ b) : E n :=
  if hab : a < b then ⟨(a,b),hab⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

private theorem pair_repr (a b : Fin n) (h : a ≠ b) :
    (pair a b h).val = (a,b) ∨ (pair a b h).val = (b,a) := by
  unfold pair; split <;> simp

private theorem pair_iff (g : E n) (a b : Fin n) (h : a ≠ b) :
    g = pair a b h ↔ (g.val.1 = a ∧ g.val.2 = b) ∨ (g.val.1 = b ∧ g.val.2 = a) := by
  have hg := g.property
  have hp := (pair a b h).property
  obtain h₁|h₁ := pair_repr a b h <;> rw [h₁] at hp <;>
    rw [Subtype.ext_iff,h₁,Prod.ext_iff] <;> dsimp at * <;> grind

/-- Edges induced by a set of vertices in the complete host. -/
def inside (U : Finset (Fin n)) : Finset (E n) :=
  univ.filter fun g => g.val.1 ∈ U ∧ g.val.2 ∈ U

private theorem mem_inside {U : Finset (Fin n)} {g : E n} :
    g ∈ inside U ↔ g.val.1 ∈ U ∧ g.val.2 ∈ U := by simp [inside]

private theorem pair_mem {U : Finset (Fin n)} {a b : Fin n} (h : a ≠ b) :
    pair a b h ∈ inside U ↔ a ∈ U ∧ b ∈ U := by
  rw [mem_inside]
  obtain hh|hh := pair_repr a b h
  · rw [hh]
  · rw [hh]; exact and_comm

private theorem pair_relabel {v : ℕ} (f : Fin v ↪ Fin n) (a b : Fin v) (h : a ≠ b) :
    relabel f (pair a b h) = pair (f a) (f b) (f.injective.ne h) := by
  apply (pair_iff ..).mpr
  have hr := relabel_endpoints f (pair a b h)
  obtain hh|hh := pair_repr a b h <;> rw [hh] at hr <;>
    rcases hr with hr|hr <;> rw [hr] <;> simp

private theorem image_full {v : ℕ} (f : Fin v ↪ Fin n) :
    (univ:Finset (E v)).image (relabel f) = inside (univ.image f) := by
  classical
  ext e
  rw [mem_inside]
  constructor
  · rintro he
    obtain ⟨g,_,rfl⟩ := mem_image.mp he
    obtain h|h := relabel_endpoints f g <;> rw [h] <;>
      exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨a,_,ha⟩ := mem_image.mp ha
    obtain ⟨b,_,hb⟩ := mem_image.mp hb
    have hab : a ≠ b := fun h => e.property.ne (ha.symm.trans ((congrArg f h).trans hb))
    refine mem_image.mpr ⟨pair a b hab,mem_univ _,?_⟩
    rw [pair_relabel]
    exact ((pair_iff ..).mpr (Or.inl ⟨ha.symm,hb.symm⟩)).symm

private theorem triangle_copies (K : Finset (E n)) :
    K ∈ copies n (univ:Finset (E 3)) ↔ ∃ U : Finset (Fin n), U.card = 3 ∧ K = inside U := by
  classical
  rw [mem_copies]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,by simp [card_image_of_injective _ f.injective],image_full f⟩
  · rintro ⟨U,hU,rfl⟩
    let eq := Fintype.equivFinOfCardEq (by simpa using hU : Fintype.card U = 3)
    let f : Fin 3 ↪ Fin n := eq.symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨f,(image_full f).trans (congrArg inside ?_)⟩
    ext v
    constructor
    · rintro h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      exact (eq.symm w).property
    · intro h
      refine mem_image.mpr ⟨eq ⟨v,h⟩,mem_univ _,?_⟩
      simp [f]

abbrev Third (e : E n) := {m : Fin n // m ≠ e.val.1 ∧ m ≠ e.val.2}

def three (e : E n) (m : Third e) : Finset (Fin n) := {e.val.1,e.val.2,m.val}

private theorem rooted_desc (e : E n) :
    ((copies n (univ:Finset (E 3))).filter (e ∈ ·)) =
      univ.image (fun m : Third e => inside (three e m)) := by
  classical
  ext K
  constructor
  · intro hK
    obtain ⟨hc,he⟩ := mem_filter.mp hK
    obtain ⟨U,hU,rfl⟩ := (triangle_copies K).mp hc
    obtain ⟨hi,hj⟩ := mem_inside.mp he
    have hij := e.property.ne
    have hcard : ((U.erase e.val.1).erase e.val.2).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,hU]
    obtain ⟨m,hm⟩ := card_eq_one.mp hcard
    have hm' : m ∈ (U.erase e.val.1).erase e.val.2 := by rw [hm]; simp
    obtain ⟨hmj,hmi,hmU⟩ := (show m ≠ e.val.2 ∧ m ≠ e.val.1 ∧ m ∈ U by simpa [mem_erase] using hm')
    let w : Third e := ⟨m,hmi,hmj⟩
    refine mem_image.mpr ⟨w,mem_univ _,congrArg inside ?_⟩
    ext x
    simp only [three,mem_insert,mem_singleton,w]
    by_cases hxi : x = e.val.1
    · simp [hxi,hi]
    by_cases hxj : x = e.val.2
    · simp [hxj,hj]
    have hh : x ∈ (U.erase e.val.1).erase e.val.2 ↔ x = m := by rw [hm,mem_singleton]
    simpa [hxi,hxj,mem_erase] using hh.symm
  · intro hK
    obtain ⟨m,_,rfl⟩ := mem_image.mp hK
    have hmi := m.property.1
    have hmj := m.property.2
    have hij := e.property.ne
    exact mem_filter.mpr ⟨(triangle_copies _).mpr ⟨three e m,by
      simp [three,hij,hmi.symm,hmj.symm],rfl⟩,mem_inside.mpr (by simp [three])⟩

private theorem rooted_inj (e : E n) : Function.Injective (fun m : Third e => inside (three e m)) := by
  intro m w h
  have hmem : pair e.val.1 m.val m.property.1.symm ∈ inside (three e m) :=
    (pair_mem _).mpr (by simp [three])
  change inside (three e m) = inside (three e w) at h
  rw [h] at hmem
  have hm := ((pair_mem _).mp hmem).2
  apply Subtype.ext
  simpa [three,m.property.1,m.property.2] using hm

private theorem erase_root (e : E n) (m : Third e) :
    (inside (three e m)).erase e =
      {pair e.val.1 m.val m.property.1.symm, pair e.val.2 m.val m.property.2.symm} := by
  ext g
  have hg := g.property
  have he := e.property
  have hm₁ := m.property.1
  have hm₂ := m.property.2
  have heq : g = e ↔ g.val.1=e.val.1 ∧ g.val.2=e.val.2 := by rw [Subtype.ext_iff,Prod.ext_iff]
  simp only [mem_erase,mem_inside,three,mem_insert,mem_singleton,pair_iff]
  grind

/-- For the actual family of all labeled triangles, there is exactly one
summand for every vertex other than the two root endpoints. -/
theorem insertion_triangle (q : ℕ) (e : E n) (z : Cube (E n)) :
    insertion q (fun _ : Unit => 3) (fun _ => copies n (univ:Finset (E 3))) () e z =
      (q:ℝ)^(-2:ℤ) * ∑ m : Third e,
        sign (z (pair e.val.1 m.val m.property.1.symm)) *
        sign (z (pair e.val.2 m.val m.property.2.symm)) := by
  classical
  unfold insertion
  congr 1
  rw [rooted_desc,Finset.sum_image (fun a _ b _ heq => rooted_inj e heq)]
  refine sum_congr rfl fun m _ => ?_
  rw [erase_root]
  have hne : pair e.val.1 m.val m.property.1.symm ≠ pair e.val.2 m.val m.property.2.symm := by
    intro h
    have hrepr := (pair_iff (pair e.val.1 m.val m.property.1.symm) _ _ _).mp h
    rcases pair_repr e.val.1 m.val m.property.1.symm with hh|hh <;>
      rw [hh] at hrepr <;> dsimp at hrepr <;> grind [m.property,e.property]
  simp [hne]

/-- The same formula at the triangle coordinate of any larger catalogue. -/
theorem insertion_triangle_of_family {H : Type*} (q : ℕ) (ord : H → ℕ)
    (fam : H → Finset (Finset (E n))) (t : H) (ho : ord t = 3)
    (hf : fam t = copies n (univ:Finset (E 3))) (e : E n) (z : Cube (E n)) :
    insertion q ord fam t e z = (q:ℝ)^(-2:ℤ) * ∑ m : Third e,
      sign (z (pair e.val.1 m.val m.property.1.symm)) *
      sign (z (pair e.val.2 m.val m.property.2.symm)) := by
  simpa only [insertion,ho,hf] using insertion_triangle q e z

end PlantedColoring.TriangleInsertion
