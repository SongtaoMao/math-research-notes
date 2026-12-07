import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Field
import PlantedColoring.RawExpansion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading terms in the connected moment used to calibrate an edge.
The color bounds use uniform independent labels, and the diagonal calculation
averages the actual products of Boolean pilot signs. -/
noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter
namespace PlantedColoring.LeadingPatterns
open PlantedColoring.Fourier PlantedColoring.DiagramMoments

variable {E V : Type*} [DecidableEq E]

/-- Equality in the incidence budget permits either smaller copies only or
exactly one copy of the full order. Each copy costs at least one. -/
theorem leading_sizes (I : Finset E) (u : E → ℕ) (v r : ℕ)
    (hbudget : r + ∑ i ∈ I, (u i - 1) ≤ v-1)
    (hsize : ∀ i ∈ I, 2 ≤ u i ∧ u i ≤ v) :
    (∀ i ∈ I, u i < v) ∨ (∃ e ∈ I, u e = v ∧ I = {e} ∧ r = 0) := by
  classical
  by_cases h : ∀ i ∈ I, u i < v
  · exact Or.inl h
  · push Not at h
    obtain ⟨e,he,hv⟩ := h
    have hu := le_antisymm (hsize e he).2 hv
    have hsum := Finset.add_sum_erase I (fun i => u i-1) he
    rw [hu] at hsum
    have hzero : ∑ i ∈ I.erase e, (u i-1) = 0 := by omega
    have hr : r = 0 := by omega
    refine Or.inr ⟨e, he, hu, ?_, hr⟩
    ext i
    constructor
    · intro hi
      by_contra hne
      have hneq : i ≠ e := by simpa using hne
      have hle := Finset.single_le_sum (f := fun z => u z-1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hneq,hi⟩)
      have := (hsize i hi).1
      omega
    · intro hmem
      exact (Finset.mem_singleton.mp hmem) ▸ he

/-- Rank zero for the equality constraints excludes every forced edge. -/
theorem no_forced_edges [Fintype V] (G : SimpleGraph V) (hr : forcedRank G = 0) :
    G = ⊥ := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hsurj : Function.Surjective G.connectedComponentMk := Quot.mk_surjective
  have hle := Fintype.card_le_of_surjective G.connectedComponentMk hsurj
  rw [forcedRank, Nat.card_eq_fintype_card] at hr
  have heq : Fintype.card V = Fintype.card G.ConnectedComponent := by omega
  have hinj := ((Fintype.bijective_iff_surjective_and_card G.connectedComponentMk).mpr
    ⟨hsurj, heq⟩).injective
  apply le_bot_iff.mp
  intro x y hxy
  exact hxy.ne (hinj (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy))

variable [Fintype E]

/-- In a single-insertion pattern with no forced edges all remaining factors
are baseline signs. Orthogonality forces the whole inserted edge set to be
exactly the observed edge set. -/
theorem single_copy_pilots (F K : Finset E) (e : E) (hF : e ∈ F) (hK : e ∈ K) :
    uniform (fun z => character (F.erase e) z * character (K.erase e) z) =
      if K = F then 1 else 0 := by
  rw [character_orthogonal]
  have h : F.erase e = K.erase e ↔ K = F := by
    constructor
    · intro he
      have hh := congrArg (insert e) he
      simpa [Finset.insert_erase hF, Finset.insert_erase hK] using hh.symm
    · rintro rfl; rfl
  simp only [h]

/-- Summing over all possible roots in the observed graph gives the diagonal
coefficient, with each distinct labeled copy counted once. -/
theorem diagonal_coefficient (F : Finset E) (copies : E → Finset (Finset E))
    (hroot : ∀ e ∈ F, ∀ K ∈ copies e, e ∈ K)
    (hself : ∀ e ∈ F, F ∈ copies e) (a : ℝ) (β : Finset E → ℝ) :
    (∑ e ∈ F, ∑ K ∈ copies e, a^(F.erase e).card * β K *
        uniform (fun z => character (F.erase e) z * character (K.erase e) z)) =
      F.card * a^(F.card-1) * β F := by
  calc
    _ = ∑ e ∈ F, a^(F.card-1)*β F := by
      apply sum_congr rfl
      intro e he
      rw [sum_eq_single F]
      · simp [single_copy_pilots F F e he he, card_erase_of_mem he]
      · intro K hK hKF
        simp [single_copy_pilots F K e he (hroot e he K hK), hKF]
      · exact fun h => (h (hself e he)).elim
    _ = _ := by simp [mul_assoc]

/-- Summation over the actual catalogue types and their rooted edge sets.
Uniqueness of the isomorphism type of `F` prevents a second diagonal parameter. -/
theorem catalogue_diagonal {H : Type*} [Fintype H] (F : Finset E) (i : H)
    (copies : H → Finset (Finset E)) (htype : ∀ t, F ∈ copies t ↔ t = i)
    (a : ℝ) (β : H → ℝ) :
    (∑ e ∈ F, ∑ t, ∑ K ∈ (copies t).filter (e ∈ ·), a^(F.erase e).card * β t *
      uniform (fun z => character (F.erase e) z * character (K.erase e) z)) =
      F.card * a^(F.card-1) * β i := by
  classical
  calc
    _ = ∑ e ∈ F, a^(F.card-1)*β i := by
      apply sum_congr rfl
      intro e he
      have inner (t : H) : (∑ K ∈ (copies t).filter (e ∈ ·), a^(F.erase e).card * β t *
          uniform (fun z => character (F.erase e) z * character (K.erase e) z)) =
          if t = i then a^(F.card-1)*β i else 0 := by
        by_cases ht : t = i
        · subst t
          rw [sum_eq_single F, if_pos rfl]
          · simp [single_copy_pilots F F e he he, card_erase_of_mem he]
          · intro K hK hne
            simp [single_copy_pilots F K e he (mem_filter.mp hK).2,hne]
          · intro hn
            exact (hn (mem_filter.mpr ⟨(htype i).mpr rfl, he⟩)).elim
        · rw [if_neg ht]
          apply sum_eq_zero
          intro K hK
          have hKF : K ≠ F := by rintro rfl; exact ht ((htype t).mp (mem_filter.mp hK).1)
          simp [single_copy_pilots F K e he (mem_filter.mp hK).2,hKF]
      simp_rw [inner]
      simp
    _ = _ := by simp [mul_assoc]

omit [DecidableEq E] [Fintype E] in
theorem diagonal_positive (F : Finset E) (hF : F.Nonempty) {a : ℝ} (ha : 0 < a) :
    0 < F.card * a^(F.card-1) :=
  mul_pos (by exact_mod_cast Finset.card_pos.mpr hF) (pow_pos ha _)

/-- Joint structural statement for a leading diagram on the original vertex
set. A surviving full-order pattern has neither further insertions nor forced
edges. The Boolean sign average identifies its full copy. -/
theorem leading_shape [Fintype V] (G : SimpleGraph V) (F I : Finset E) (u : E → ℕ)
    (copy : E → Finset E) (v : ℕ) (hI : I ⊆ F)
    (hbudget : forcedRank G + ∑ i ∈ I, (u i-1) = v-1)
    (hsize : ∀ i ∈ I, 2 ≤ u i ∧ u i ≤ v) (hroot : ∀ i ∈ I, i ∈ copy i)
    (hpilot : ∀ e ∈ I, I = {e} → G = ⊥ →
      uniform (fun z => character (F.erase e) z * character ((copy e).erase e) z) ≠ 0) :
    (∀ i ∈ I, u i < v) ∨ (∃ e ∈ F, I = {e} ∧ G = ⊥ ∧ copy e = F ∧ u e = v) := by
  rcases leading_sizes I u v _ hbudget.le hsize with h | ⟨e,he,hu,hIe,hr⟩
  · exact Or.inl h
  · have hG := no_forced_edges G hr
    have hp := hpilot e he hIe hG
    rw [single_copy_pilots F (copy e) e (hI he) (hroot e he)] at hp
    by_cases hc : copy e = F
    · exact Or.inr ⟨e, hI he, hIe, hG, hc, hu⟩
    · simp [hc] at hp

section Colors
variable {J D C : Type*}

private def collisionEquiv (x y : D) (hxy : x ≠ y) (C : Type*) :
    {c : D → C // c x = c y} ≃ ({z : D // z ≠ x} → C) where
  toFun c z := c.val z.val
  invFun g := ⟨fun z => if h : z = x then g ⟨y,hxy.symm⟩ else g ⟨z,h⟩, by simp [hxy.symm]⟩
  left_inv c := by
    apply Subtype.ext
    funext z
    by_cases hz : z = x
    · subst z; simpa using c.property.symm
    · simp [hz]
  right_inv g := by funext z; simp [z.property]

private theorem indicator_avg {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    avg (fun a => if p a then (1:ℝ) else 0) =
      (Fintype.card {x // p x} : ℝ) / Fintype.card A := by
  simp [avg, Fintype.card_subtype]

/-- Two distinct independent uniform labels agree with probability exactly
`1/q`. This remains true for labels indexed by contracted components. -/
theorem collision_probability [Fintype D] (x y : D) (hxy : x ≠ y) (q : ℕ) (hq : 0 < q) :
    avg (fun c : D → Fin q => if c x = c y then (1:ℝ) else 0) = 1/q := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [indicator_avg (fun c : D → Fin q => c x = c y), Fintype.card_congr (collisionEquiv x y hxy (Fin q)),
    Fintype.card_congr (Equiv.funSplitAt x (Fin q)), Fintype.card_prod, Fintype.card_fin]
  push_cast
  have hcard : (0:ℝ) < Fintype.card ({z : D // z ≠ x} → Fin q) := by
    exact_mod_cast Fintype.card_pos
  field_simp

/-- The inequalities on an ordered list of pairs (duplicates cause no problem). -/
def properOn (J₀ : Finset J) (l r : J → D) (c : D → C) : Prop :=
  ∀ j ∈ J₀, c (l j) ≠ c (r j)

private theorem avg_le' {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private theorem avg_sum' {A : Type*} [Fintype A] (S : Finset J) (f : J → A → ℝ) :
    avg (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, avg (f j) := by
  unfold avg
  rw [sum_comm, Finset.sum_div]

private theorem avg_add' {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

/-- Union bound for the probability of violating at least one inequality on
a component coloring. -/
theorem proper_probability [Fintype D] (J₀ : Finset J) (l r : J → D)
    (hne : ∀ j ∈ J₀, l j ≠ r j) (q : ℕ) (hq : 0 < q) :
    let p := avg (fun c : D → Fin q => if properOn J₀ l r c then (1:ℝ) else 0)
    1 - J₀.card/q ≤ p ∧ p ≤ 1 := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let good (c : D → Fin q) : ℝ := if properOn J₀ l r c then 1 else 0
  let bad (j : J) (c : D → Fin q) : ℝ := if c (l j) = c (r j) then 1 else 0
  have ub := avg_le' (f := good) (g := fun _ => 1) (fun c => by dsimp [good]; split <;> norm_num)
  rw [avg_one] at ub
  have pt (c : D → Fin q) : 1 ≤ good c + ∑ j ∈ J₀, bad j c := by
    have hnn : ∀ j ∈ J₀, 0 ≤ bad j c := by intro j _; simp [bad]; positivity
    by_cases hg : properOn J₀ l r c
    · simpa [good,hg] using sum_nonneg hnn
    · obtain ⟨j,hj,hc⟩ : ∃ j ∈ J₀, c (l j) = c (r j) := by
        simpa [properOn] using hg
      simpa [good,hg,bad,hc] using single_le_sum hnn hj
  have lb := avg_le' pt
  rw [avg_one, avg_add', avg_sum'] at lb
  have hsum : ∑ j ∈ J₀, avg (bad j) = J₀.card/q := by
    calc
      _ = ∑ _j ∈ J₀, (1:ℝ)/q :=
        sum_congr rfl fun j hj => collision_probability (l j) (r j) (hne j hj) q hq
      _ = _ := by simp [div_eq_mul_inv]
  rw [hsum] at lb
  change 1 - J₀.card/q ≤ avg good ∧ avg good ≤ 1
  exact ⟨by linarith, ub⟩

variable [Fintype V]
local instance quotientFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofFinite _

private def contractedEquiv (G : SimpleGraph V) (J₀ : Finset J) (l r : J → V) (C : Type*) :
    {c : V → C // respects G c ∧ properOn J₀ l r c} ≃
    {d : G.ConnectedComponent → C // properOn J₀
      (fun j => G.connectedComponentMk (l j)) (fun j => G.connectedComponentMk (r j)) d} where
  toFun c := ⟨componentColorEquiv G C ⟨c.val,c.property.1⟩, c.property.2⟩
  invFun d := ⟨((componentColorEquiv G C).symm d.val).val,
    ((componentColorEquiv G C).symm d.val).property, d.property⟩
  left_inv _ := rfl
  right_inv d := Subtype.ext ((componentColorEquiv G C).apply_symm_apply d.val)

/-- The exact conditional mass after imposing all forced equalities is the
mass of the inequalities for independent labels on the components. -/
theorem conditional_color_mass (G : SimpleGraph V) (J₀ : Finset J) (l r : J → V)
    (q : ℕ) (hq : 0 < q) :
    (q:ℝ)^forcedRank G * avg (fun c : V → Fin q =>
      if respects G c ∧ properOn J₀ l r c then 1 else 0) =
    avg (fun d : G.ConnectedComponent → Fin q =>
      if properOn J₀ (fun j => G.connectedComponentMk (l j))
        (fun j => G.connectedComponentMk (r j)) d then 1 else 0) := by
  classical
  have hc := Fintype.card_le_of_surjective G.connectedComponentMk Quot.mk_surjective
  have hdim : Fintype.card V = Fintype.card G.ConnectedComponent + forcedRank G := by
    rw [forcedRank,Nat.card_eq_fintype_card]; omega
  rw [indicator_avg (fun c : V → Fin q => respects G c ∧ properOn J₀ l r c),
    indicator_avg (fun d : G.ConnectedComponent → Fin q => properOn J₀
      (fun j => G.connectedComponentMk (l j)) (fun j => G.connectedComponentMk (r j)) d),
    Fintype.card_congr (contractedEquiv G J₀ l r (Fin q))]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hdim, pow_add]
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  push_cast
  ring

/-- The normalized color weight is zero for an inconsistent inequality, and
otherwise differs from one by at most the number of inequalities divided by q. -/
theorem color_weight_error (G : SimpleGraph V) (J₀ : Finset J) (l r : J → V)
    (q : ℕ) (hq : 0 < q) :
    let consistent := ∀ j ∈ J₀, G.connectedComponentMk (l j) ≠ G.connectedComponentMk (r j)
    let p := (q:ℝ)^forcedRank G * avg (fun c : V → Fin q =>
      if respects G c ∧ properOn J₀ l r c then 1 else 0)
    (consistent → 1-J₀.card/q ≤ p ∧ p ≤ 1) ∧ (¬consistent → p = 0) := by
  dsimp only
  rw [conditional_color_mass G J₀ l r q hq]
  refine ⟨fun h => proper_probability _ _ _ h q hq, ?_⟩
  intro h
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hh (c : G.ConnectedComponent → Fin q) : ¬properOn J₀
      (fun j => G.connectedComponentMk (l j)) (fun j => G.connectedComponentMk (r j)) c :=
    fun hc => hc j hj (congrArg c he)
  simp [avg, hh]

/-- Actual leading color coefficient of a fixed pattern in the connected
normalized moment. -/
theorem color_weight_limit (G : SimpleGraph V) (J₀ : Finset J) (l r : J → V) :
    Tendsto (fun q : ℕ => (q:ℝ)^forcedRank G * avg (fun c : V → Fin q =>
      if respects G c ∧ properOn J₀ l r c then 1 else 0)) atTop
      (𝓝 (if ∀ j ∈ J₀, G.connectedComponentMk (l j) ≠ G.connectedComponentMk (r j)
        then 1 else 0)) := by
  by_cases h : ∀ j ∈ J₀, G.connectedComponentMk (l j) ≠ G.connectedComponentMk (r j)
  · rw [if_pos h]
    have hnat : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun q : ℕ => 1-(J₀.card:ℝ)/q) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
        (hnat.inv_tendsto_atTop.const_mul (J₀.card:ℝ)) (a := (1 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with q hq
      exact ((color_weight_error G J₀ l r q hq).1 h).1
    · filter_upwards [eventually_ge_atTop 1] with q hq
      exact ((color_weight_error G J₀ l r q hq).1 h).2
  · rw [if_neg h]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact ((color_weight_error G J₀ l r q hq).2 h).symm

end Colors

section PolynomialRow
variable {H P : Type*}

/-- A polynomial with one variable for each shape of order strictly less
than `v`. Its monomials are the products of inserted shape parameters. -/
def lowerPolynomial (D : Finset P) (roots : P → Finset E) (shape : P → E → H)
    (ord : H → ℕ) (v : ℕ) (c : P → ℝ) :
    MvPolynomial {h : H // ord h < v} ℝ :=
  ∑ p ∈ D, MvPolynomial.C (c p) * ∏ e ∈ roots p,
    if h : ord (shape p e) < v then MvPolynomial.X ⟨shape p e,h⟩ else 0

/-- Evaluation recovers precisely the lower-order part of the finite pattern
sum, including empty insertion sets and repeated types. -/
theorem lower_polynomial_eval (D : Finset P) (roots : P → Finset E) (shape : P → E → H)
    (ord : H → ℕ) (v : ℕ) (c : P → ℝ) (β : H → ℝ) :
    MvPolynomial.eval (fun h => β h.val) (lowerPolynomial D roots shape ord v c) =
      ∑ p ∈ D with (∀ e ∈ roots p, ord (shape p e) < v),
        c p * ∏ e ∈ roots p, β (shape p e) := by
  rw [lowerPolynomial, map_sum, sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [map_mul, MvPolynomial.eval_C, map_prod]
  by_cases h : ∀ e ∈ roots p, ord (shape p e) < v
  · rw [if_pos h]
    congr 1
    apply prod_congr rfl
    intro e he
    simp [h e he]
  · rw [if_neg h, mul_eq_zero]
    right
    push Not at h
    obtain ⟨e,he,hbig⟩ := h
    apply prod_eq_zero he
    simp [not_lt.mpr hbig]

/-- Once patterns have been separated by the incidence equality and pilot
parity, the limiting row is triangular in the shape parameters. -/
theorem triangular_row (F : Finset E) (copies : E → Finset (Finset E))
    (hroot : ∀ e ∈ F, ∀ K ∈ copies e, e ∈ K)
    (hself : ∀ e ∈ F, F ∈ copies e) (tag : Finset E → H)
    (D : Finset P) (roots : P → Finset E) (shape : P → E → H)
    (ord : H → ℕ) (v : ℕ) (c : P → ℝ) (a : ℝ) (β : H → ℝ) :
    (∑ e ∈ F, ∑ K ∈ copies e, a^(F.erase e).card * β (tag K) *
        uniform (fun z => character (F.erase e) z * character (K.erase e) z)) +
      (∑ p ∈ D with (∀ e ∈ roots p, ord (shape p e) < v),
        c p * ∏ e ∈ roots p, β (shape p e)) =
    F.card * a^(F.card-1)*β (tag F) +
      MvPolynomial.eval (fun h => β h.val) (lowerPolynomial D roots shape ord v c) := by
  rw [lower_polynomial_eval]
  congr 1
  exact diagonal_coefficient F copies hroot hself a (fun K => β (tag K))

end PolynomialRow
section RawPatterns
open PlantedColoring.RawExpansion
open PlantedColoring.GraphLaw (Edge)
variable {W H : Type*} [Fintype W] [LinearOrder W]
variable {copies : Copies W H} {F : Finset (Edge W)}

def insertionRoots (d : Diagram copies F) : Finset F :=
  univ.filter fun e => (d e).isRight = true

def choiceOrder (ord : H → ℕ) {e : Edge W} (c : Choice copies e) : ℕ :=
  match c with
  | .inl _ => 1
  | .inr x => ord x.1

def forcedGraph (d : Diagram copies F) : SimpleGraph W :=
  equalGraph (fun e => forced (d e)) (fun e => e.val.val.1) (fun e => e.val.val.2)

omit [Fintype W] in
private theorem forced_false_of_bot {d : Diagram copies F} (hg : forcedGraph d = ⊥) (e : F) :
    forced (d e) = false := by
  by_contra hf
  have ht : forced (d e) = true := Bool.eq_true_of_not_eq_false hf
  have he : (forcedGraph d).Adj e.val.val.1 e.val.val.2 :=
    ⟨e.val.property.ne, e, ht, Or.inl ⟨rfl,rfl⟩⟩
  rw [hg] at he
  exact he

omit [Fintype W] in
/-- The actual multiplicity array in the raw-moment expansion detects a
mismatch between the inserted copy and the observed edge set. -/
theorem single_raw_copy {d : Diagram copies F} (e : F) (K : Finset (Edge W))
    (heK : e.val ∈ K) (hi : pilots (d e) = K.erase e.val)
    (hb : ∀ j : F, j ≠ e → pilots (d j) = {j.val})
    (heven : ∀ p, Even (RawExpansion.multiplicity d p)) : K = F := by
  classical
  have hcount (p : Edge W) : multiplicity d p =
      (if p ∈ K.erase e.val then 1 else 0) + (if p ∈ F.erase e.val then 1 else 0) := by
    unfold RawExpansion.multiplicity
    rw [← Finset.add_sum_erase univ (fun j : F => if p ∈ pilots (d j) then 1 else 0)
      (mem_univ e), hi]
    congr 1
    calc
      _ = ∑ j ∈ univ.erase e, if p = j.val then 1 else 0 := by
        apply sum_congr rfl
        intro j hj
        simp only [hb j (mem_erase.mp hj).1, mem_singleton]
      _ = _ := by
        by_cases h : p ∈ F.erase e.val
        · obtain ⟨hne,hF⟩ := mem_erase.mp h
          let z : F := ⟨p,hF⟩
          rw [sum_eq_single z, if_pos h]
          · simp [z]
          · intro j _ hj
            exact if_neg (fun heq => hj (Subtype.ext heq.symm))
          · intro hn
            exact (hn (mem_erase.mpr ⟨(fun heq => hne (congrArg Subtype.val heq)),mem_univ _⟩)).elim
        · rw [if_neg h]
          apply sum_eq_zero
          intro j hj
          apply if_neg
          rintro rfl
          exact h (mem_erase.mpr ⟨fun heq => (mem_erase.mp hj).1 (Subtype.ext heq),j.property⟩)
  have hsupport : K.erase e.val = F.erase e.val := by
    ext p
    have h := heven p
    rw [hcount] at h
    by_cases hk : p ∈ K.erase e.val <;> by_cases hf : p ∈ F.erase e.val <;> simp_all
  have h := congrArg (insert e.val) hsupport
  simpa [insert_erase heK, insert_erase e.property] using h

/-- Classification on the exact `RawExpansion.Diagram` summands. The
hypotheses are the incidence equality, copy-order bounds, and even pilot
multiplicities from the raw expectation. -/
theorem classify_raw (d : Diagram copies F) (ord : H → ℕ) (v : ℕ)
    (hbudget : forcedRank (forcedGraph d) +
      ∑ e ∈ insertionRoots d, (choiceOrder ord (d e)-1) ≤ v-1)
    (hsize : ∀ e ∈ insertionRoots d,
      2 ≤ choiceOrder ord (d e) ∧ choiceOrder ord (d e) ≤ v)
    (heven : ∀ p, Even (RawExpansion.multiplicity d p)) :
    (∀ e ∈ insertionRoots d, choiceOrder ord (d e) < v) ∨
    (∃ (e : F) (t : H) (K : {S // S ∈ (copies t).filter (e.val ∈ ·)}),
      d e = .inr ⟨t,K⟩ ∧ ord t = v ∧ K.val = F ∧ forcedGraph d = ⊥ ∧
      ∀ j : F, j ≠ e → d j = .inl true) := by
  rcases leading_sizes (insertionRoots d) (fun e => choiceOrder ord (d e)) v _
    hbudget hsize with h | ⟨e,he,hu,hrts,hrank⟩
  · exact Or.inl h
  · have hg := no_forced_edges (forcedGraph d) hrank
    have hbase (j : F) (hj : j ≠ e) : d j = .inl true := by
      cases hh : d j with
      | inl b =>
        cases b
        · have hx := forced_false_of_bot hg j
          simp [hh,forced] at hx
        · rfl
      | inr x =>
        have hx : j ∈ insertionRoots d := by simp [insertionRoots,hh]
        exact (hj (mem_singleton.mp (hrts ▸ hx))).elim
    cases hh : d e with
    | inl b => simp [insertionRoots,hh] at he
    | inr x =>
      obtain ⟨t,K⟩ := x
      have hc := single_raw_copy (d := d) e K.val (mem_filter.mp K.property).2
        (by simp [hh,pilots]) (fun j hj => by simp [hbase j hj,pilots]) heven
      exact Or.inr ⟨e,t,K,hh,by simpa [hh,choiceOrder] using hu,hc,hg,hbase⟩

/-- Endpoints occupied by a labeled edge set; the surrounding host may also
contain isolated vertices. -/
def edgeVertices (S : Finset (Edge W)) : Finset W :=
  S.biUnion fun e => {e.val.1,e.val.2}

def insertionVertices (d : Diagram copies F) : Finset W :=
  univ.biUnion fun e : F => match d e with
    | .inl _ => ∅
    | .inr x => edgeVertices x.2.val

def externalCount (d : Diagram copies F) : ℕ :=
  (insertionVertices d \ edgeVertices F).card

def surplus (d : Diagram copies F) (ord : H → ℕ) : ℕ :=
  (forcedRank (forcedGraph d) + ∑ e ∈ insertionRoots d, (choiceOrder ord (d e)-1)) -
    ((edgeVertices F).card-1 + 2*externalCount d)

/-- Direct classification from the manuscript's `w = Δ = 0`, using the
actual distinct external vertex names and actual raw pilot multiplicities. -/
theorem classify_zero_surplus (d : Diagram copies F) (ord : H → ℕ)
    (hord : ∀ t K, K ∈ copies t → ord t = (edgeVertices K).card)
    (hw : externalCount d = 0) (hΔ : surplus d ord = 0)
    (heven : ∀ p, Even (RawExpansion.multiplicity d p)) :
    (∀ e ∈ insertionRoots d, choiceOrder ord (d e) < (edgeVertices F).card) ∨
    (∃ (e : F) (t : H) (K : {S // S ∈ (copies t).filter (e.val ∈ ·)}),
      d e = .inr ⟨t,K⟩ ∧ ord t = (edgeVertices F).card ∧ K.val = F ∧ forcedGraph d = ⊥ ∧
      ∀ j : F, j ≠ e → d j = .inl true) := by
  apply classify_raw d ord _ _ _ heven
  · unfold surplus at hΔ
    rw [hw] at hΔ
    omega
  · intro e he
    cases hh : d e with
    | inl b => simp [insertionRoots,hh] at he
    | inr z =>
      obtain ⟨t,K⟩ := z
      simp only [choiceOrder]
      rw [hord t K.val (mem_filter.mp K.property).1]
      have hmem : e.val ∈ K.val := (mem_filter.mp K.property).2
      have hp : ({e.val.val.1,e.val.val.2} : Finset W) ⊆ edgeVertices K.val := by
        intro x hx
        exact mem_biUnion.mpr ⟨e.val,hmem,hx⟩
      have hcopy : edgeVertices K.val ⊆ insertionVertices d := by
        intro x hx
        apply mem_biUnion.mpr
        exact ⟨e,mem_univ _, by simpa [hh] using hx⟩
      have hsub : insertionVertices d ⊆ edgeVertices F := by
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hw)
      exact ⟨by simpa [e.val.property.ne] using card_le_card hp, card_le_card (hcopy.trans hsub)⟩

/-- The exact color factor used by `RawExpansion.localFactor_colors` obeys
the leading-term estimate, uniformly in the size of the ambient vertex set. -/
theorem raw_color_weight (d : Diagram copies F) (q : ℕ) (hq : 0 < q) :
    let G := forcedGraph d
    let good := ∀ i : F, forced (d i) = false →
      G.connectedComponentMk i.val.val.1 ≠ G.connectedComponentMk i.val.val.2
    let p := (q:ℝ)^forcedRank G * avg (colorMask G
      (extraColors (q := q) (fun i => forced (d i)) (fun i => i.val.val.1) (fun i => i.val.val.2)))
    (good → |p-1| ≤ (F.card:ℝ)/q) ∧ (¬good → p = 0) := by
  classical
  let J := univ.filter fun i : F => forced (d i) = false
  let l (i : F) := i.val.val.1
  let r (i : F) := i.val.val.2
  have hc (c : W → Fin q) : extraColors (fun i => forced (d i)) l r c ↔ properOn J l r c := by
    simp [extraColors,properOn,J]
  have bound := color_weight_error (forcedGraph d) J l r q hq
  have hi : @Pi.instFintype W (fun _ => Fin q) (Classical.decEq W) ‹Fintype W›
      (fun _ => Fin.fintype q) =
    @Pi.instFintype W (fun _ => Fin q) LinearOrder.toDecidableEq ‹Fintype W›
      (fun _ => Fin.fintype q) := Subsingleton.elim _ _
  rw [hi] at bound
  dsimp only at bound ⊢
  have hmask : colorMask (forcedGraph d) (extraColors (q := q) (fun i => forced (d i)) l r) =
      fun c => if respects (forcedGraph d) c ∧ properOn J l r c then (1:ℝ) else 0 := by
    funext c
    simp only [colorMask,hc]
  rw [hmask]
  have hcard : J.card ≤ F.card := by simpa [J] using
    (Finset.card_filter_le univ (fun i : F => forced (d i) = false))
  have hguards : (∀ j ∈ J, (forcedGraph d).connectedComponentMk (l j) ≠
      (forcedGraph d).connectedComponentMk (r j)) ↔
      (∀ i : F, forced (d i) = false → (forcedGraph d).connectedComponentMk i.val.val.1 ≠
      (forcedGraph d).connectedComponentMk i.val.val.2) := by simp [J,l,r]
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := bound.1 (hguards.mpr h)
    have hfrac : (J.card:ℝ)/q ≤ (F.card:ℝ)/q := div_le_div_of_nonneg_right
      (by exact_mod_cast hcard) (by positivity)
    apply abs_le.mpr
    constructor
    · linarith
    · linarith [show (0:ℝ) ≤ F.card/q by positivity]
  · exact fun h => bound.2 (fun hh => h (hguards.mp hh))

/-- Value of the actual raw local factor in a diagonal diagram, including
its color constraints. Normalization exactly cancels the insertion cost. -/
theorem raw_diagonal_term {q : ℕ} (hq : 0 < q) (d : Diagram copies F)
    (ord : H → ℕ) (β : H → ℝ) (e : F) (t : H)
    (K : {S // S ∈ (copies t).filter (e.val ∈ ·)}) (he : d e = .inr ⟨t,K⟩)
    (ho : 1 ≤ ord t) (hb : ∀ i : F, i ≠ e → d i = .inl true) :
    (q:ℝ)^(ord t-1) * avg (localFactor ord β d (q := q)) =
      β t * (1/2:ℝ)^(F.card-1) * avg (fun c : W → Fin q =>
        if ∀ i : F, c i.val.val.1 ≠ c i.val.val.2 then 1 else 0) := by
  classical
  have hscalar : (∏ i : F, scalar q ord β (d i)) =
      (β t*(q:ℝ)^(1-(ord t:ℤ))) * (1/2:ℝ)^(F.card-1) := by
    rw [← Finset.mul_prod_erase univ (fun i : F => scalar q ord β (d i)) (mem_univ e),he]
    simp only [scalar]
    congr 1
    calc
      _ = ∏ _i ∈ univ.erase e, (1/2:ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [hb i (mem_erase.mp hi).1]
      _ = _ := by simp
  have hflag (i : F) : forced (d i) = false := by
    by_cases hh : i = e
    · subst i; simp [he,forced]
    · simp [hb i hh,forced]
  have hc (c : W → Fin q) : localFactor ord β d c =
      ((β t*(q:ℝ)^(1-(ord t:ℤ)))*(1/2:ℝ)^(F.card-1)) *
        (if ∀ i : F, c i.val.val.1 ≠ c i.val.val.2 then 1 else 0) := by
    rw [localFactor,prod_mul_distrib,hscalar]
    congr 1
    by_cases hh : ∀ i : F, c i.val.val.1 ≠ c i.val.val.2
    · simp [indicator,hflag,hh]
    · obtain ⟨i,hi⟩ : ∃ i : F, c i.val.val.1 = c i.val.val.2 := by simpa using hh
      rw [if_neg hh]
      apply prod_eq_zero (mem_univ i)
      simp [indicator,hflag,hi]
  rw [funext hc, avg_mul]
  have hp : (q:ℝ)^(ord t-1) * (q:ℝ)^(1-(ord t:ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0)]
    simp [Nat.cast_sub ho]
  linear_combination (β t * (1/2:ℝ)^(F.card-1) *
    avg (fun c : W → Fin q => if ∀ i : F, c i.val.val.1 ≠ c i.val.val.2 then 1 else 0)) * hp

end RawPatterns

/-- For a fixed connected pattern, positive external-vertex count or positive
incidence surplus kills its normalized contribution. The parameter bound is
uniform when the constant `C` is shared by the parameter box. -/
theorem subleading_vanish {q x y : ℕ → ℝ} (w Δ : ℕ) (h : 0 < w ∨ 0 < Δ) (C : ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hq : Tendsto q atTop atTop)
    (hb : ∀ᶠ n in atTop, |y n| ≤ C*(x n)^w * (q n)⁻¹^Δ) :
    Tendsto y atTop (𝓝 0) := by
  have hg := ((hx.pow w).const_mul C).mul (hq.inv_tendsto_atTop.pow Δ)
  have hz : C*0^w*(0:ℝ)^Δ = 0 := by
    rcases h with hw | hd
    · simp [zero_pow hw.ne']
    · simp [zero_pow hd.ne']
  rw [hz] at hg
  apply (tendsto_zero_iff_abs_tendsto_zero y).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun n => abs_nonneg (y n)) hb

end PlantedColoring.LeadingPatterns
