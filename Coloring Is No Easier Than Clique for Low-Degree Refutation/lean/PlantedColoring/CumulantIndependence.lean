import PlantedColoring.DiagramMoments

import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding

/-! The linear coefficient of the replica polynomial is the usual joint cumulant.
Independent groups give a product with a double zero at the origin. -/
noncomputable section
open scoped BigOperators Classical Polynomial
open Polynomial
namespace PlantedColoring.CumulantIndependence
open PlantedColoring.DiagramMoments

variable {J K : Type*} [Fintype J]

private def partOf (π : Partition J) (j : J) : π.parts :=
  ⟨π.part j, π.part_mem.2 (Finset.mem_univ _)⟩

private def representative (π : Partition J) (b : π.parts) : J :=
  (π.nonempty_of_mem_parts b.property).choose

private theorem own (π : Partition J) (b : π.parts) : partOf π (representative π b) = b :=
  Subtype.ext (π.part_eq_of_mem b.property (π.nonempty_of_mem_parts b.property).choose_spec)

private theorem part_eq (π : Partition J) (i j : J) :
    i ∈ π.part j ↔ partOf π i = partOf π j :=
  by
    rw [π.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
    change _ ↔ (⟨π.part i, _⟩ : π.parts) = ⟨π.part j, _⟩
    constructor
    · intro h; apply Subtype.ext; exact h
    · intro h; exact congrArg (fun b : π.parts => b.val) h

private def useLabels (x : Σ π : Partition J, π.parts ↪ K) (j : J) : K :=
  x.2 (partOf x.1 j)

/-- Naming the blocks injectively is equivalent to assigning an arbitrary replica to each factor. -/
private def labelEquiv : (Σ π : Partition J, π.parts ↪ K) ≃ (J → K) := by
  apply Equiv.ofBijective useLabels
  constructor
  · rintro ⟨π,f⟩ ⟨ρ,g⟩ hh
    have hp (j : J) : π.part j = ρ.part j := by
      ext i
      rw [part_eq, part_eq, ← f.injective.eq_iff, ← g.injective.eq_iff]
      change (useLabels ⟨π,f⟩ i = useLabels ⟨π,f⟩ j) ↔ _
      rw [hh]
      rfl
    have hi (π ρ : Partition J) (h : ∀ j, π.part j = ρ.part j) : π.parts ⊆ ρ.parts := by
      intro b hb
      obtain ⟨j,hj⟩ := π.nonempty_of_mem_parts hb
      rw [← π.part_eq_of_mem hb hj,h]
      exact ρ.part_mem.2 (Finset.mem_univ _)
    have hp' : π = ρ := Finpartition.ext ((hi π ρ hp).antisymm (hi ρ π (fun j => (hp j).symm)))
    subst ρ
    have hfg : f = g := by
      ext b
      simpa only [useLabels,own] using congrFun hh (representative π b)
    rw [hfg]
  · intro f
    let π : Partition J := Finpartition.ofSetoid (Setoid.ker f)
    have rel (i j : J) : partOf π i = partOf π j ↔ f i = f j := by
      rw [← part_eq, Finpartition.mem_part_ofSetoid_iff_rel]
      exact eq_comm
    let g : π.parts ↪ K := ⟨fun b => f (representative π b), fun a b hab => by
      simpa only [own] using (rel _ _).mpr hab⟩
    refine ⟨⟨π,g⟩, funext fun j => ?_⟩
    exact (rel _ _).mp (own π (partOf π j))

/-- The replica counting polynomial for an arbitrary finite family of block moments. -/
def replica (M : Finset J → ℝ) : ℝ[X] :=
  ∑ π : Partition J, descPochhammer ℝ π.parts.card * C (∏ b ∈ π.parts, M b)

private theorem zero_eval (k : ℕ) : (descPochhammer ℝ (k+1)).eval 0 = 0 := by
  simp [descPochhammer_succ_left]

private theorem linear_coeff (k : ℕ) :
    (descPochhammer ℝ (k+1)).coeff 1 = (-1 : ℝ)^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X]
    rw [coeff_zero_eq_eval_zero, zero_eval]
    rw [← C_eq_natCast, coeff_mul_C, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring

private theorem pos_parts [Nonempty J] (π : Partition J) : 0 < π.parts.card :=
  Finset.card_pos.mpr ⟨_, (partOf π (Classical.arbitrary J)).property⟩

theorem replica_zero [Nonempty J] (M : Finset J → ℝ) : (replica M).eval 0 = 0 := by
  simp only [replica, eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_eq_zero
  intro π _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pos_parts π).ne'
  simp [hn]

theorem replica_linear [Nonempty J] (M : Finset J → ℝ) :
    (replica M).coeff 1 = cumulant M := by
  simp only [replica, finsetSum_coeff, coeff_mul_C, cumulant]
  apply Finset.sum_congr rfl
  intro π _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pos_parts π).ne'
  simp [hn, linear_coeff]

def fiber (f : J → K) (k : K) : Finset J := Finset.univ.filter (fun j => f j = k)

private theorem labeled_product [Fintype K] (M : Finset J → ℝ) (hM : M ∅ = 1)
    (π : Partition J) (a : π.parts ↪ K) :
    (∏ k, M (fiber (useLabels ⟨π,a⟩) k)) = ∏ b ∈ π.parts, M b := by
  let s := Finset.univ.image a
  have hz (k : K) (hk : k ∉ s) : fiber (useLabels ⟨π,a⟩) k = ∅ := by
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    exact hk (Finset.mem_image.mpr ⟨partOf π j, Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩)
  have hb (b : π.parts) : fiber (useLabels ⟨π,a⟩) (a b) = b.val := by
    ext j
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, useLabels,
      a.injective.eq_iff]
    exact ⟨fun h => (Subtype.ext_iff.mp h) ▸ π.mem_part (Finset.mem_univ j),
      fun h => Subtype.ext (π.part_eq_of_mem b.property h)⟩
  calc
    _ = ∏ k ∈ s, M (fiber (useLabels ⟨π,a⟩) k) :=
      (Finset.prod_subset (Finset.subset_univ s) (fun k _ hk => (congrArg M (hz k hk)).trans hM)).symm
    _ = ∏ b : π.parts, M (fiber (useLabels ⟨π,a⟩) (a b)) := Finset.prod_image a.injective.injOn
    _ = ∏ b : π.parts, M b.val := by simp only [hb]
    _ = _ := Finset.prod_coe_sort _ _

/-- Evaluation at n counts all assignments of factors to n independently labeled copies. -/
theorem replica_eval (M : Finset J → ℝ) (hM : M ∅ = 1) (n : ℕ) :
    (replica M).eval (n : ℝ) = ∑ g : J → Fin n, ∏ k, M (fiber g k) := by
  let e := labelEquiv (J := J) (K := Fin n)
  rw [← e.sum_comp (fun g => ∏ k, M (fiber g k)), Fintype.sum_sigma]
  simp only [replica, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  apply Finset.sum_congr rfl
  intro π _
  change _ = ∑ a : π.parts ↪ Fin n, ∏ k, M (fiber (useLabels ⟨π,a⟩) k)
  simp [labeled_product M hM π, Fintype.card_embedding_eq]

/-- The replica evaluation identity with an arbitrary finite set as the replica labels. -/
theorem replica_eval_type (M : Finset J → ℝ) (hM : M ∅ = 1) (B : Type*) [Fintype B] :
    (replica M).eval (Fintype.card B : ℝ) = ∑ g : J → B, ∏ k, M (fiber g k) := by
  let e := labelEquiv (J := J) (K := B)
  rw [← e.sum_comp (fun g => ∏ k, M (fiber g k)), Fintype.sum_sigma]
  simp only [replica, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  apply Finset.sum_congr rfl
  intro π _
  change _ = ∑ a : π.parts ↪ B, ∏ k, M (fiber (useLabels ⟨π,a⟩) k)
  simp [labeled_product M hM π, Fintype.card_embedding_eq]

def restrictSet {L : Type*} [Fintype L] (i : L → J) (b : Finset J) : Finset L :=
  Finset.univ.filter fun l => i l ∈ b

private theorem restrict_fiber {L : Type*} [Fintype L] (i : L → J) (g : J → K) (k : K) :
    restrictSet i (fiber g k) = fiber (fun a => g (i a)) k := by
  ext a
  simp [restrictSet, fiber]

/-- The replica polynomial factors when the moments split across two independent groups. -/
theorem replica_factor {L R : Type*} [Fintype L] [Fintype R]
    (e : J ≃ L ⊕ R) (M : Finset J → ℝ) (ML : Finset L → ℝ) (MR : Finset R → ℝ)
    (hM : M ∅ = 1) (hL : ML ∅ = 1) (hR : MR ∅ = 1)
    (h : ∀ b, M b = ML (restrictSet (fun l => e.symm (.inl l)) b) *
      MR (restrictSet (fun r => e.symm (.inr r)) b)) :
    replica M = replica ML * replica MR := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨n,rfl⟩
  change (replica M).eval (n : ℝ) = _
  rw [eval_mul, replica_eval M hM, replica_eval ML hL, replica_eval MR hR]
  let a := (e.arrowCongr (Equiv.refl (Fin n))).trans (Equiv.sumArrowEquivProdArrow L R (Fin n))
  let fl := fun g : L → Fin n => ∏ k, ML (fiber g k)
  let fr := fun g : R → Fin n => ∏ k, MR (fiber g k)
  have he (g : J → Fin n) : (∏ k, M (fiber g k)) = fl (a g).1 * fr (a g).2 := by
    simp_rw [h, restrict_fiber, Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  calc
    _ = ∑ x : (L → Fin n) × (R → Fin n), fl x.1 * fr x.2 :=
      a.sum_comp (fun x => fl x.1 * fr x.2)
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, fl,fr]

/-- The usual joint cumulant vanishes for any split into two nonempty independent groups. -/
theorem cumulant_of_independent_split {L R : Type*} [Fintype L] [Fintype R]
    [Nonempty J] [Nonempty L] [Nonempty R]
    (e : J ≃ L ⊕ R) (M : Finset J → ℝ) (ML : Finset L → ℝ) (MR : Finset R → ℝ)
    (hM : M ∅ = 1) (hL : ML ∅ = 1) (hR : MR ∅ = 1)
    (h : ∀ b, M b = ML (restrictSet (fun l => e.symm (.inl l)) b) *
      MR (restrictSet (fun r => e.symm (.inr r)) b)) : cumulant M = 0 := by
  rw [← replica_linear, replica_factor e M ML MR hM hL hR h, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_eval_zero, replica_zero]

section Dependence
variable {P : Type*} [Fintype P] {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- Link precisely the component factors which use a common pilot coordinate. -/
def pilotGraph (m : J → P → ℕ) : SimpleGraph J where
  Adj i j := i ≠ j ∧ ∃ p, m i p ≠ 0 ∧ m j p ≠ 0
  symm := ⟨fun _ _ ⟨h,p,hi,hj⟩ => ⟨h.symm,p,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[to_additive]
private theorem prod_split {L R T : Type*} [Fintype L] [Fintype R] [CommMonoid T]
    (e : J ≃ L ⊕ R) (b : Finset J) (f : J → T) :
    (∏ j ∈ b, f j) =
    (∏ l ∈ restrictSet (fun l => e.symm (.inl l)) b, f (e.symm (.inl l))) *
    (∏ r ∈ restrictSet (fun r => e.symm (.inr r)) b, f (e.symm (.inr r))) := by
  have h := e.symm.prod_comp (fun j => if j ∈ b then f j else 1)
  rw [Fintype.prod_sum_type] at h
  simpa [restrictSet, Finset.prod_filter] using h.symm

private theorem local_split {L R : Type*} [Fintype L] [Fintype R] (e : J ≃ L ⊕ R)
    (f : (j : J) → X j → ℝ) (m : J → P → ℕ)
    (hs : ∀ p, (∀ l, m (e.symm (.inl l)) p = 0) ∨ (∀ r, m (e.symm (.inr r)) p = 0))
    (b : Finset J) :
    blockMoment f m b =
      blockMoment (fun l => f (e.symm (.inl l))) (fun l => m (e.symm (.inl l)))
        (restrictSet (fun l => e.symm (.inl l)) b) *
      blockMoment (fun r => f (e.symm (.inr r))) (fun r => m (e.symm (.inr r)))
        (restrictSet (fun r => e.symm (.inr r)) b) := by
  simp only [block_expectation]
  rw [prod_split e b (fun j => avg (f j))]
  let bl := restrictSet (fun l => e.symm (.inl l)) b
  let br := restrictSet (fun r => e.symm (.inr r)) b
  have he : (∀ p, Even (∑ j ∈ b, m j p)) ↔
      (∀ p, Even (∑ l ∈ bl, m (e.symm (.inl l)) p)) ∧
      (∀ p, Even (∑ r ∈ br, m (e.symm (.inr r)) p)) := by
    have hp (p : P) : Even (∑ j ∈ b, m j p) ↔
        Even (∑ l ∈ bl, m (e.symm (.inl l)) p) ∧ Even (∑ r ∈ br, m (e.symm (.inr r)) p) := by
      rw [sum_split e b (fun j => m j p)]
      rcases hs p with hl|hr
      · simp [bl, br, hl]
      · simp [bl, br, hr]
    simp_rw [hp]
    exact forall_and
  simp only [he]
  change _ = (_ * (if ∀ p, Even (∑ l ∈ bl, m (e.symm (.inl l)) p) then 1 else 0)) *
    (_ * (if ∀ p, Even (∑ r ∈ br, m (e.symm (.inr r)) p) then 1 else 0))
  split_ifs <;> simp_all

/-- A nonzero diagram cumulant forces an actual connected pilot-overlap graph. -/
theorem nonzero_pilot_connected [Nonempty J] (f : (j : J) → X j → ℝ) (m : J → P → ℕ)
    (hn : cumulant (blockMoment f m) ≠ 0) : (pilotGraph m).Connected := by
  constructor
  intro u v
  by_contra huv
  let atU := fun j => (pilotGraph m).Reachable u j
  let L := {j // atU j}
  let R := {j // ¬atU j}
  let _ : Nonempty L := ⟨⟨u, SimpleGraph.Reachable.refl _⟩⟩
  let _ : Nonempty R := ⟨⟨v, huv⟩⟩
  let e : J ≃ L ⊕ R := (Equiv.sumCompl atU).symm
  have hs (p : P) : (∀ l : L, m (e.symm (.inl l)) p = 0) ∨ (∀ r : R, m (e.symm (.inr r)) p = 0) := by
    by_cases h : ∀ l : L, m l.val p = 0
    · exact Or.inl h
    · obtain ⟨l,hl⟩ := not_forall.mp h
      right
      intro r
      by_contra! hr
      have hne : l.val ≠ r.val := fun eq => r.property (eq ▸ l.property)
      exact r.property (l.property.trans (show (pilotGraph m).Adj l.val r.val from ⟨hne,p,hl,hr⟩).reachable)
  apply hn
  apply cumulant_of_independent_split e _ _ _ _ _ _ (local_split e f m hs)
  all_goals simp [block_expectation]

/-- If every occurrence of a pilot is incident to a common vertex for that pilot, and all
incidence vertices are covered by the component factors, a surviving cumulant forces the
incidence graph itself to be connected. No global connectivity hypothesis is needed. -/
theorem incidence_connected_of_support [Nonempty J] {A E : Type*}
    (tail head : E → A) (anchor : J → A) (pilotSite : P → A)
    (f : (j : J) → X j → ℝ) (m : J → P → ℕ)
    (hn : cumulant (blockMoment f m) ≠ 0)
    (locality : ∀ j p, m j p ≠ 0 →
      Relation.EqvGen (fun u v => ∃ e, tail e = u ∧ head e = v) (anchor j) (pilotSite p))
    (coverage : ∀ x, ∃ j, Relation.EqvGen (fun u v => ∃ e, tail e = u ∧ head e = v)
      (anchor j) x) : PlantedColoring.Incidence.Connected tail head := by
  let rel := fun u v => ∃ e, tail e = u ∧ head e = v
  have adj {j k : J} (h : (pilotGraph m).Adj j k) : Relation.EqvGen rel (anchor j) (anchor k) := by
    obtain ⟨_,p,hj,hk⟩ := h
    exact .trans _ _ _ (locality j p hj) (.symm _ _ (locality k p hk))
  have walk {j k : J} (w : (pilotGraph m).Walk j k) : Relation.EqvGen rel (anchor j) (anchor k) := by
    induction w with
    | nil => exact .refl _
    | cons h _ ih => exact .trans _ _ _ (adj h) ih
  intro a b
  obtain ⟨j,hj⟩ := coverage a
  obtain ⟨k,hk⟩ := coverage b
  obtain ⟨w⟩ := (nonzero_pilot_connected f m hn).preconnected j k
  exact .trans _ _ _ (.symm _ _ hj) (.trans _ _ _ (walk w) hk)

end Dependence
end PlantedColoring.CumulantIndependence
