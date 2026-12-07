import PlantedColoring.GraphLaw

import PlantedColoring.DegreeBound

import Mathlib.Data.Fintype.EquivFin

/-! Count the actual edge sets in the Fourier sum by their numbers of
vertices and edges. Vertices are named by a map from Fin v; each of the d
edges can then be specified by two names. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PlantedColoring.GraphCount
open GraphLaw Fourier DegreeBound

variable {V : Type*} [Fintype V] [LinearOrder V]

def vertices (S : Finset (Edge V)) : Finset V :=
  S.biUnion fun e => {e.val.1, e.val.2}

omit [Fintype V] in
private theorem ends {S : Finset (Edge V)} {e : Edge V} (he : e ∈ S) :
    e.val.1 ∈ vertices S ∧ e.val.2 ∈ vertices S := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> exact ⟨e, he, by simp⟩

private def namedPair (S : Finset (Edge V)) (e : S) : vertices S × vertices S :=
  (⟨e.val.val.1, (ends e.property).1⟩, ⟨e.val.val.2, (ends e.property).2⟩)

def shape (S : Finset (Edge V)) : ℕ × ℕ := (S.card, (vertices S).card)

omit [Fintype V] in
theorem shape_bounds {S : Finset (Edge V)} (hS : S.Nonempty) :
    2 ≤ (shape S).2 ∧ (shape S).2 ≤ 2*(shape S).1 ∧ (shape S).1 ≤ (shape S).2^2 := by
  classical
  obtain ⟨e,he⟩ := hS
  have hsub : {e.val.1,e.val.2} ⊆ vertices S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ (ends he).1
    · exact (Finset.mem_singleton.mp h) ▸ (ends he).2
  have hsize : (vertices S).card ≤ S.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => by simp [Finset.card_pair a.property.ne])
  have hinj : Function.Injective (namedPair S) := by
    intro e f hef
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.val) hef) (congrArg (fun p => p.2.val) hef)
  refine ⟨?_, by simpa [shape, Nat.mul_comm] using hsize, ?_⟩
  · simpa [shape, Finset.card_pair e.property.ne] using Finset.card_le_card hsub
  · simpa [shape, sq, Fintype.card_prod] using Fintype.card_le_of_injective _ hinj

private abbrev Code (V : Type*) (d v : ℕ) := (Fin v → V) × (Fin d → Fin v × Fin v)

private def decode {d v : ℕ} (c : Code V d v) : Finset (V × V) :=
  Finset.univ.image fun i => (c.1 (c.2 i).1, c.1 (c.2 i).2)

omit [Fintype V] in
private theorem represent (S : Finset (Edge V)) {d v : ℕ} (hs : shape S = (d,v)) :
    ∃ code : Code V d v, decode code = S.image Subtype.val := by
  classical
  let a : vertices S ≃ Fin v := Fintype.equivFinOfCardEq
    (by simpa [shape] using congrArg Prod.snd hs)
  let b : S ≃ Fin d := Fintype.equivFinOfCardEq
    (by simpa [shape] using congrArg Prod.fst hs)
  let code : Code V d v := (fun i => (a.symm i).val, fun j =>
    (a (namedPair S (b.symm j)).1, a (namedPair S (b.symm j)).2))
  refine ⟨code, ?_⟩
  ext p
  simp only [decode, Finset.mem_image, Finset.mem_univ, true_and, code,
    Equiv.symm_apply_apply, namedPair, Prod.mk.eta]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨(b.symm j).val, (b.symm j).property, h⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨b ⟨e,he⟩, by simp⟩

def bucket (D : ℕ) (p : ℕ × ℕ) : Finset (Finset (Edge V)) :=
  (nonconstantFamily D).filter (shape · = p)

/-- For n labeled vertices, at most n^v v^(2d) edge sets have shape (d,v). -/
theorem bucket_card (D d v : ℕ) :
    (bucket (V := V) D (d,v)).card ≤ (Fintype.card V)^v * v^(2*d) := by
  classical
  have hinj : Function.Injective (fun S : Finset (Edge V) => S.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  let B := bucket (V := V) D (d,v)
  have hsub : (B.image (fun S => S.image Subtype.val)) ⊆ (Finset.univ.image (decode (V := V) (d := d) (v := v))) := by
    intro s hs
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨c,hc⟩ := represent S (Finset.mem_filter.mp hS).2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩
  calc
    B.card = (B.image (fun S => S.image Subtype.val)).card := (Finset.card_image_of_injective B hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ Fintype.card (Code V d v) := Finset.card_image_le.trans (by simp)
    _ = _ := by simp [Code, Fintype.card_prod, pow_mul, sq]

theorem shape_mem_cells {D : ℕ} {S : Finset (Edge V)} (h : S ∈ nonconstantFamily D) :
    shape S ∈ cells D := by
  obtain ⟨hn,hD⟩ := Finset.mem_erase.mp h
  have hne := Finset.nonempty_iff_ne_empty.mpr hn
  have b := shape_bounds hne
  have hd := (Finset.mem_filter.mp hD).2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne,hd⟩,
    Finset.mem_Icc.mpr ⟨by omega, b.2.1.trans (Nat.mul_le_mul_left 2 hd)⟩⟩

/-- The cell sum counts each nonconstant character exactly once. -/
theorem sum_buckets (D : ℕ) (m : Finset (Edge V) → ℝ) :
    mass D (bucket D) m = ∑ S ∈ nonconstantFamily D, (m S)^2 :=
  Finset.sum_fiberwise_of_maps_to (fun _ h => shape_mem_cells h) _

private theorem real_count (n D : ℕ) (hn : 0 < n) (p : ℕ × ℕ) (hp : p ∈ cells D) :
    ((bucket (V := Fin n) D p).card : ℝ) ≤
      Real.exp ((p.2 : ℝ)*logSize n + 2*(p.1 : ℝ)*Real.log p.2) := by
  obtain ⟨d,v⟩ := p
  have hv : 0 < v := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h := bucket_card (V := Fin n) D d v
  simp only [Fintype.card_fin] at h
  have h' : ((bucket (V := Fin n) D (d,v)).card : ℝ) ≤
      (n:ℝ)^v * (v:ℝ)^(2*d) := by exact_mod_cast h
  convert h' using 1
  change Real.exp ((v:ℝ) * Real.log n + 2*(d:ℝ)*Real.log v) = _
  rw [Real.exp_add]
  congr 1
  · rw [← Real.log_pow, Real.exp_log (pow_pos hn' _)]
  · have hlog := Real.log_pow (v : ℝ) (2*d)
    push_cast at hlog
    rw [← hlog, Real.exp_log (pow_pos hv' _)]

/-- For laws on actual labeled graphs, the moment estimate alone implies the
claimed convergence of the projected likelihood throughout the degree range. -/
theorem projected_energy_tends_one (P : (n : ℕ) → Law (Edge (Fin n))) (D : ℕ → ℕ)
    {A ε : ℝ} (hA : 2 ≤ A) (hε : 0 < ε) (hD : admissible D)
    (hmom : ∀ᶠ n in atTop, ∀ S ∈ nonconstantFamily (E := Edge (Fin n)) (D n),
      |moment (P n) S| ≤ Real.exp (A*(S.card:ℝ)*Real.log (A*(S.card:ℝ)) -
      (1+ε)*((vertices S).card:ℝ)*logSize n/2)) :
    Tendsto (fun n => uniform (fun x => (projected (P n) (D n) x)^2)) atTop (𝓝 1) := by
  have hmass := summed_mass_tends_zero D (fun n => bucket (V := Fin n) (D n))
    (fun n => moment (P n)) hA hε hD
  have hs : ∀ n, ∀ p ∈ cells (D n), (bucket (V := Fin n) (D n) p).Nonempty →
      2 ≤ p.2 ∧ p.2 ≤ 2*p.1 ∧ p.1 ≤ p.2^2 := by
    rintro n p _ ⟨S,hS⟩
    obtain ⟨hf,rfl⟩ := Finset.mem_filter.mp hS
    exact shape_bounds (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hf).1)
  have lim := hmass (Eventually.of_forall hs)
    ((eventually_ge_atTop 1).mono fun n hn => real_count n (D n) hn)
    (hmom.mono (by
      rintro n h p _ S hS
      obtain ⟨hf,rfl⟩ := Finset.mem_filter.mp hS
      exact h S hf))
  simpa only [sum_buckets, projected_energy, add_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).add lim

end PlantedColoring.GraphCount
