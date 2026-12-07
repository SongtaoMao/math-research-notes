import PlantedColoring.Hypercontractivity

import PlantedColoring.LowDegrees

import Mathlib.Logic.Equiv.Fintype

/-! Vertex relabeling for the actual graph law. In particular calibration of
one labeled copy of a template propagates to every isomorphic copy. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.Equivariance
open PlantedColoring GraphLaw MomentMap Fourier
variable {a b c n v r : ℕ}

private def represents {n : ℕ} (e : Edge (Fin n)) (u w : Fin n) : Prop :=
  e.val = (u,w) ∨ e.val = (w,u)

theorem relabel_endpoints (f : Fin a ↪ Fin b) (e : Edge (Fin a)) :
    (relabel f e).val = (f e.val.1,f e.val.2) ∨ (relabel f e).val = (f e.val.2,f e.val.1) := by
  unfold relabel
  split <;> simp

private theorem represents_unique {e d : Edge (Fin n)} {x y : Fin n}
    (h : represents e x y) (h' : represents d x y) : e = d := by
  have he := e.property
  have hd := d.property
  apply Subtype.ext
  rcases h with h|h <;> rcases h' with h'|h' <;> rw [h] at he <;> rw [h'] at hd <;> grind

@[simp] theorem relabel_refl (e : Edge (Fin n)) : relabel (Function.Embedding.refl _) e = e :=
  represents_unique (relabel_endpoints _ e) (Or.inl rfl)

theorem relabel_comp (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (e : Edge (Fin a)) :
    relabel g (relabel f e) = relabel (f.trans g) e := by
  apply represents_unique _ (relabel_endpoints (f.trans g) e)
  have hg := relabel_endpoints g (relabel f e)
  rcases relabel_endpoints f e with h|h <;> rw [h] at hg
  · exact hg
  · exact hg.symm

theorem relabel_injective (f : Fin a ↪ Fin b) : Function.Injective (relabel f) := by
  intro e d h
  have he := relabel_endpoints f e
  have hd := relabel_endpoints f d
  rw [h] at he
  apply represents_unique _ (Or.inl (show d.val = (d.val.1,d.val.2) from rfl))
  rcases he with he|he <;> rcases hd with hd|hd
  · exact Or.inl (Prod.ext (f.injective (congrArg Prod.fst (he.symm.trans hd)))
      (f.injective (congrArg Prod.snd (he.symm.trans hd))))
  · exact Or.inr (Prod.ext (f.injective (congrArg Prod.fst (he.symm.trans hd)))
      (f.injective (congrArg Prod.snd (he.symm.trans hd))))
  · exact Or.inr (Prod.ext (f.injective (congrArg Prod.snd (he.symm.trans hd)))
      (f.injective (congrArg Prod.fst (he.symm.trans hd))))
  · exact Or.inl (Prod.ext (f.injective (congrArg Prod.snd (he.symm.trans hd)))
      (f.injective (congrArg Prod.fst (he.symm.trans hd))))

theorem image_relabel_comp (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (S : Finset (Edge (Fin a))) :
    (S.image (relabel f)).image (relabel g) = S.image (relabel (f.trans g)) := by
  rw [Finset.image_image]
  simp only [Function.comp_def,relabel_comp]

/-- An arbitrary vertex permutation induces a permutation of simple edges,
including when it reverses their canonical endpoint order. -/
def edgePerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Edge (Fin n)) where
  toFun := relabel π.toEmbedding
  invFun := relabel π.symm.toEmbedding
  left_inv e := by
    rw [relabel_comp]
    convert relabel_refl e using 2
    ext; simp
  right_inv e := by
    rw [relabel_comp]
    convert relabel_refl e using 2
    ext; simp

@[simp] theorem edgePerm_apply (π : Equiv.Perm (Fin n)) (e : Edge (Fin n)) :
    edgePerm π e = relabel π.toEmbedding e := rfl

theorem image_copy {pattern : Finset (Edge (Fin v))} {F : Finset (Edge (Fin a))}
    (hF : F ∈ copies a pattern) (f : Fin a ↪ Fin b) : F.image (relabel f) ∈ copies b pattern := by
  obtain ⟨g,rfl⟩ := (mem_copies _ _).mp hF
  exact (mem_copies _ _).mpr ⟨g.trans f,(image_relabel_comp g f pattern).symm⟩

/-- Any two labeled copies of one template in the same host differ by a
permutation of the host vertices. -/
theorem copies_related {pattern : Finset (Edge (Fin v))} {F T : Finset (Edge (Fin n))}
    (hF : F ∈ copies n pattern) (hT : T ∈ copies n pattern) :
    ∃ π : Equiv.Perm (Fin n), F.image (relabel π.toEmbedding) = T := by
  obtain ⟨f,rfl⟩ := (mem_copies _ _).mp hF
  obtain ⟨g,rfl⟩ := (mem_copies _ _).mp hT
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have eq : f.trans π.toEmbedding = g := Function.Embedding.ext fun x => hπ x
  exact ⟨π,by rw [image_relabel_comp,eq]⟩


/-- Permuting the labels on a source template leaves its whole family of
host copies unchanged. This allows any representative of a catalogue orbit. -/
theorem copies_source_relabel (π : Equiv.Perm (Fin v)) (T : Finset (Edge (Fin v))) (n : ℕ) :
    copies n (T.image (relabel π.toEmbedding)) = copies n T := by
  ext F
  rw [mem_copies, mem_copies]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨π.toEmbedding.trans f,(image_relabel_comp π.toEmbedding f T).symm⟩
  · rintro ⟨f,rfl⟩
    refine ⟨π.symm.toEmbedding.trans f,?_⟩
    rw [image_relabel_comp]
    have he : π.toEmbedding.trans (π.symm.toEmbedding.trans f) = f :=
      Function.Embedding.ext fun x => by simp
    rw [he]

private theorem perm_mem_image (P : Equiv.Perm (Edge (Fin n))) (e : Edge (Fin n))
    (F : Finset (Edge (Fin n))) : P e ∈ F.image P ↔ e ∈ F := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    exact P.injective he ▸ ha
  · exact fun h => Finset.mem_image_of_mem _ h

theorem rooted_image (π : Equiv.Perm (Fin n)) (pattern : Finset (Edge (Fin v)))
    (e : Edge (Fin n)) :
    ((copies n pattern).filter (e ∈ ·)).image (Finset.image (edgePerm π)) =
    (copies n pattern).filter (edgePerm π e ∈ ·) := by
  ext T
  constructor
  · intro h
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨image_copy hm π.toEmbedding,Finset.mem_image_of_mem _ he⟩
  · intro h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    let P := edgePerm π
    let F := T.image P.symm
    have hFT : F.image P = T := by simp [F,Finset.image_image,Function.comp_def]
    have hm' : F ∈ copies n pattern := image_copy hm π.symm.toEmbedding
    have he' : e ∈ F := (perm_mem_image P e F).mp (hFT ▸ he)
    exact Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hm',he'⟩,hFT⟩

variable (order : Fin r → ℕ) (pattern : (i : Fin r) → Finset (Edge (Fin (order i))))

theorem insertion_relabel (π : Equiv.Perm (Fin n)) (q : ℕ) (i : Fin r)
    (e : Edge (Fin n)) (z : Cube (Edge (Fin n))) :
    GraphLaw.insertion q order (families order pattern n) i (edgePerm π e) z =
    GraphLaw.insertion q order (families order pattern n) i e (z ∘ edgePerm π) := by
  unfold GraphLaw.insertion families
  rw [← rooted_image π,Finset.sum_image (Finset.image_injective (edgePerm π).injective).injOn]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  rw [← Finset.image_erase (edgePerm π).injective,Finset.prod_image (edgePerm π).injective.injOn]
  rfl

theorem raw_relabel (π : Equiv.Perm (Fin n)) {q : ℕ} (colors : Fin n → Fin q)
    (z : Cube (Edge (Fin n))) (β : Fin r → ℝ) (e : Edge (Fin n)) :
    raw colors z order (families order pattern n) β (edgePerm π e) =
    raw (colors ∘ π) (z ∘ edgePerm π) order (families order pattern n) β e := by
  have hcolor : colors (edgePerm π e).val.1 = colors (edgePerm π e).val.2 ↔
      colors (π e.val.1) = colors (π e.val.2) := by
    rcases relabel_endpoints π.toEmbedding e with h|h <;> change (edgePerm π e).val = _ at h <;> rw [h]
    · rfl
    · exact eq_comm
  unfold raw
  simp only [hcolor,Function.comp_apply,insertion_relabel]


/-- The latent colors and pilots pull back along mutually compatible
permutations, giving a bijection of the whole uniform sample space. -/
private def samplePerm (π : Equiv.Perm (Fin n)) (q : ℕ) :
    Equiv.Perm ((Fin n → Fin q) × Cube (Edge (Fin n))) :=
  (π.symm.arrowCongr (Equiv.refl (Fin q))).prodCongr
    ((edgePerm π).symm.arrowCongr (Equiv.refl Bool))

private theorem latent_sum_relabel (π : Equiv.Perm (Fin n)) (q : ℕ) (β : Fin r → ℝ)
    (F : Finset (Edge (Fin n))) (k : ℝ → ℝ) :
    (∑ x : (Fin n → Fin q) × Cube (Edge (Fin n)), ∏ e ∈ F.image (edgePerm π),
        k (raw x.1 x.2 order (families order pattern n) β e)) =
    ∑ x : (Fin n → Fin q) × Cube (Edge (Fin n)), ∏ e ∈ F,
        k (raw x.1 x.2 order (families order pattern n) β e) := by
  apply Fintype.sum_equiv (samplePerm π q)
  intro x
  rw [Finset.prod_image (edgePerm π).injective.injOn]
  exact Finset.prod_congr rfl fun e _ => congrArg k (raw_relabel order pattern π x.1 x.2 β e)

/-- The raw moments of every labeled copy agree, with no restriction on
the parameter values, the diagram, or the number of colors. -/
theorem rawMoment_relabel (π : Equiv.Perm (Fin n)) (q : ℕ) (β : Fin r → ℝ)
    (F : Finset (Edge (Fin n))) :
    Hypercontractivity.rawMoment order pattern q (F.image (relabel π.toEmbedding)) β =
    Hypercontractivity.rawMoment order pattern q F β := by
  unfold Hypercontractivity.rawMoment
  congr 1
  exact latent_sum_relabel order pattern π q β F id

theorem clippedMoment_relabel (π : Equiv.Perm (Fin n)) (q : ℕ) (β : Fin r → ℝ)
    (F : Finset (Edge (Fin n))) :
    clippedMoment order pattern (q := q) (F.image (relabel π.toEmbedding)) β =
    clippedMoment order pattern (q := q) F β := by
  unfold clippedMoment
  congr 1
  exact latent_sum_relabel order pattern π q β F GraphLaw.clip

theorem degree_relabel (π : Equiv.Perm (Fin n)) (F : Finset (Edge (Fin n))) (x : Fin n) :
    Switching.degree (endpoints (F.image (edgePerm π))) (π x) =
    Switching.degree (endpoints F) x := by
  rw [LowDegrees.degree_count,LowDegrees.degree_count,Finset.filter_image,
      Finset.card_image_of_injective _ (edgePerm π).injective]
  congr 1
  apply Finset.filter_congr
  intro e _
  rcases relabel_endpoints π.toEmbedding e with h|h <;> change (edgePerm π e).val = _ at h <;>
    rw [h] <;> simp [or_comm]

theorem planted_moment_relabel (π : Equiv.Perm (Fin n)) (q : ℕ) [NeZero q] (β : Fin r → ℝ)
    (F : Finset (Edge (Fin n))) :
    moment (planted q order (families order pattern n) β) (F.image (relabel π.toEmbedding)) =
    moment (planted q order (families order pattern n) β) F := by
  have heven : (∀ x, Even (Switching.degree (endpoints (F.image (edgePerm π))) x)) ↔
      ∀ x, Even (Switching.degree (endpoints F) x) := by
    constructor
    · intro h x
      simpa only [degree_relabel] using h (π x)
    · intro h y
      obtain ⟨x,rfl⟩ := π.surjective y
      rw [degree_relabel]
      exact h x
  change (∀ x, Even (Switching.degree (endpoints (F.image (relabel π.toEmbedding))) x)) ↔ _ at heven
  rw [planted_moment,planted_moment]
  by_cases h : ∀ x, Even (Switching.degree (endpoints F) x)
  · rw [if_pos h, if_pos (heven.mpr h)]
    exact clippedMoment_relabel order pattern π q β F
  · rw [if_neg h, if_neg (fun hf => h (heven.mp hf))]

theorem clippedMoment_of_copies (q : ℕ) (β : Fin r → ℝ)
    {T : Finset (Edge (Fin v))} {F F' : Finset (Edge (Fin n))}
    (hF : F ∈ copies n T) (hF' : F' ∈ copies n T) :
    clippedMoment order pattern (q := q) F' β = clippedMoment order pattern (q := q) F β := by
  obtain ⟨π,rfl⟩ := copies_related hF hF'
  exact clippedMoment_relabel order pattern π q β F

/-- A single calibration zero per template suffices for all its copies
inside the host graph after the terminal independent switch. -/
theorem calibrated_copies (q : ℕ) [NeZero q] (representative : Fin r → Finset (Edge (Fin n)))
    (hrep : ∀ i, representative i ∈ copies n (pattern i)) (β : Fin r → ℝ)
    (hzero : normalized order pattern q representative β = 0) :
    ∀ i, ∀ F ∈ copies n (pattern i), moment (planted q order (families order pattern n) β) F = 0 := by
  intro i F hF
  obtain ⟨π,rfl⟩ := copies_related (hrep i) hF
  rw [planted_moment_relabel]
  exact zero_gives_moments order pattern q representative β hzero i

end PlantedColoring.Equivariance
