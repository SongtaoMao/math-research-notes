import PlantedColoring.MomentMap

import PlantedColoring.Clipping

/-! Count copies of an actual labeled pattern containing a prescribed root. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.RootedCopies
open GraphLaw MomentMap

variable {n v : ℕ}

private def lifts (h : Edge (Fin v)) (e : Edge (Fin n)) (b : Bool) :
    Finset (Fin v ↪ Fin n) := Finset.univ.filter fun f =>
  f h.val.1 = (if b then e.val.1 else e.val.2) ∧
  f h.val.2 = (if b then e.val.2 else e.val.1)

private theorem lifts_card (h : Edge (Fin v)) (e : Edge (Fin n)) (b : Bool) :
    (lifts h e b).card ≤ n^(v-2) := by
  classical
  let R : Finset (Fin v) := {h.val.1,h.val.2}
  let encode (f : lifts h e b) (i : (Rᶜ : Finset (Fin v))) := f.val i.val
  have inj : Function.Injective encode := by
    intro f g hfg
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have hf := (Finset.mem_filter.mp f.property).2
    have hg := (Finset.mem_filter.mp g.property).2
    by_cases hi : i = h.val.1
    · subst i; exact hf.1.trans hg.1.symm
    by_cases hj : i = h.val.2
    · subst i; exact hf.2.trans hg.2.symm
    · exact congrFun hfg ⟨i,by simp [R,hi,hj]⟩
  have bound := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at bound
  simpa only [Fintype.card_coe, R, Finset.card_pair h.property.ne] using bound

/-- Two orientations for the root, one choice for its source edge, and at
most n choices for each of the remaining v−2 vertices. -/
theorem rooted_card (pattern : Finset (Edge (Fin v))) (e : Edge (Fin n)) :
    ((copies n pattern).filter (e ∈ ·)).card ≤ (2*pattern.card)*n^(v-2) := by
  classical
  let orientations := pattern ×ˢ (Finset.univ : Finset Bool)
  let img (p : Edge (Fin v) × Bool) :=
    (lifts p.1 e p.2).image (fun f => pattern.image (relabel f))
  have sub : (copies n pattern).filter (e ∈ ·) ⊆ orientations.biUnion img := by
    intro F hF
    obtain ⟨hcopy,he⟩ := Finset.mem_filter.mp hF
    obtain ⟨f,rfl⟩ := (mem_copies pattern F).mp hcopy
    obtain ⟨h,hh,eq⟩ := Finset.mem_image.mp he
    have step (b : Bool) (h1 : f ∈ lifts h e b) :
        pattern.image (relabel f) ∈ orientations.biUnion img := by
      exact Finset.mem_biUnion.mpr ⟨(h,b),Finset.mem_product.mpr ⟨hh,Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨f,h1,rfl⟩⟩
    have heq := congrArg Subtype.val eq
    unfold relabel at heq
    split at heq
    · apply step true
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst heq,congrArg Prod.snd heq⟩
    · apply step false
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd heq,congrArg Prod.fst heq⟩
  apply (Finset.card_le_card sub).trans
  have hb : (orientations.biUnion img).card ≤ orientations.card * n^(v-2) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => Finset.card_image_le.trans (lifts_card ..))
  simpa [orientations, Nat.mul_comm 2] using hb

/-- Delete the root from each copy to obtain distinct Walsh characters. -/
def supports (pattern : Finset (Edge (Fin v))) (e : Edge (Fin n)) :=
  ((copies n pattern).filter (e ∈ ·)).image (fun F => F.erase e)

theorem actual_insertion {r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (i : Fin r)
    (hv : 2 ≤ order i) (q : ℕ) (e : Edge (Fin n)) (z : Fourier.Cube (Edge (Fin n))) :
    GraphLaw.insertion q order (families order pattern n) i e z =
    Clipping.insertion q (order i-2) (supports (pattern i) e) z := by
  have hexp : 1 - (order i:ℤ) = -((order i - 2 + 1 : ℕ) : ℤ) := by omega
  have hw : (q:ℝ)^(1 - (order i:ℤ)) = 1/(q:ℝ)^(order i-2+1) := by
    rw [hexp, zpow_neg, zpow_natCast, one_div]
  unfold GraphLaw.insertion Clipping.insertion Fourier.expansion supports families
  rw [Finset.sum_image (Clipping.erase_root_injective _ _ (fun _ h => (Finset.mem_filter.mp h).2))]
  rw [hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  rw [Fourier.character, Finset.prod_ite_mem_eq]

/-- The variance estimate of the paper for the actual isomorphic copies, with
an explicit constant equal to the number of oriented pattern edges. -/
theorem actual_insertion_square {r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (i : Fin r)
    (hv : 2 ≤ order i) (q : ℕ) (e : Edge (Fin n)) (hn : 0 < n) (hq : n ≤ q^2) :
    Fourier.uniform (fun z =>
      (GraphLaw.insertion q order (families order pattern n) i e z)^2) ≤
        (2*((pattern i).card:ℝ))/n := by
  simp_rw [actual_insertion order pattern i hv]
  apply Clipping.insertion_square_bound _ _ (by exact_mod_cast hn) (by exact_mod_cast hq)
  exact_mod_cast Finset.card_image_le.trans (rooted_card (pattern i) e)

end PlantedColoring.RootedCopies
