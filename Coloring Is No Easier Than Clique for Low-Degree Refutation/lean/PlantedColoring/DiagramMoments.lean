import PlantedColoring.Switching

import PlantedColoring.Incidence

import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Exact finite-color and pilot expectations for one labeled diagram and their joint cumulant. -/
noncomputable section
open scoped BigOperators Classical
namespace PlantedColoring.DiagramMoments

variable {A : Type*} [Fintype A]

/-- Expectation under the uniform law on a finite set. -/
def avg (f : A → ℝ) : ℝ := (∑ x, f x) / Fintype.card A

theorem avg_mul (a : ℝ) (f : A → ℝ) : avg (fun x => a * f x) = a * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_prod {B : Type*} [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    avg (fun x : A × B => f x.1 * g x.2) = avg f * avg g := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.mul_sum, ← Finset.sum_mul,
    div_mul_div_comm]

theorem avg_pi {J : Type*} [Fintype J] {X : J → Type*} [∀ j, Fintype (X j)]
    (f : (j : J) → X j → ℝ) :
    avg (fun x : ∀ j, X j => ∏ j, f j (x j)) = ∏ j, avg (f j) := by
  classical
  simp [avg, ← Fintype.prod_sum, Fintype.card_pi, Finset.prod_div_distrib]

theorem avg_one [Nonempty A] : avg (fun _ : A => (1 : ℝ)) = 1 := by
  simp [avg, Fintype.card_ne_zero]

variable {V : Type*} (G : SimpleGraph V)

/-- Equalities forced by the edges of a graph on the base vertices. -/
def respects {C : Type*} (f : V → C) : Prop := ∀ ⦃x y⦄, G.Adj x y → f x = f y

private theorem respects_walk {C : Type*} {f : V → C} (h : respects G f) {x y : V}
    (p : G.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

def componentColorEquiv (C : Type*) :
    {f : V → C // respects G f} ≃ (G.ConnectedComponent → C) where
  toFun f := Quot.lift f.val (fun _ _ ⟨p⟩ => respects_walk G f.property p)
  invFun c := ⟨fun v => c (G.connectedComponentMk v),
    fun _ _ h => congrArg c (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩
  left_inv _ := rfl
  right_inv _ := funext (fun z => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) z)

variable [Fintype V]

def forcedRank : ℕ := Fintype.card V - Nat.card G.ConnectedComponent

private def componentDarts (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.Dart) ≃ G.Dart where
  toFun x := ⟨(x.2.fst.1, x.2.snd.1), x.2.adj⟩
  invFun d := ⟨G.connectedComponentMk d.fst,
    ⟨(⟨d.fst, rfl⟩, ⟨d.snd, (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm⟩),
      d.adj⟩⟩
  left_inv := by
    rintro ⟨c, ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,e⟩⟩
    change G.connectedComponentMk x = c at hx
    cases hx
    rfl
  right_inv _ := rfl

/-- On a spanning forest the component rank is exactly the number of its forced edges. -/
theorem forest_rank (hG : G.IsAcyclic) : forcedRank G = G.edgeFinset.card := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hd := Fintype.card_congr (componentDarts G)
  rw [Fintype.card_sigma, G.dart_card_eq_twice_card_edges] at hd
  simp only [SimpleGraph.dart_card_eq_twice_card_edges, ← Finset.mul_sum] at hd
  have he : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) = G.edgeFinset.card := by
    omega
  have hverts : (∑ c : G.ConnectedComponent, Fintype.card c) = Fintype.card V := by
    have eqv : (Σ c : G.ConnectedComponent, c) ≃ V :=
      Equiv.sigmaFiberEquiv G.connectedComponentMk
    simpa only [Fintype.card_sigma] using Fintype.card_congr eqv
  simp_rw [← fun c => (hG.isTree_connectedComponent c).card_edgeFinset] at hverts
  rw [Finset.sum_add_distrib, he] at hverts
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hverts
  rw [forcedRank, Nat.card_eq_fintype_card]
  omega

/-- Exact probability of any set of equal-color constraints for independent uniform labels. -/
theorem equality_mass (q : ℕ) (hq : 0 < q) :
    avg (fun c : V → Fin q => @ite ℝ (respects G c) (Classical.propDecidable _) 1 0) =
      ((q : ℝ) ^ forcedRank G)⁻¹ := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hc : Fintype.card G.ConnectedComponent ≤ Fintype.card V :=
    Fintype.card_le_of_surjective G.connectedComponentMk Quot.mk_surjective
  have hd : Fintype.card V = Fintype.card G.ConnectedComponent + forcedRank G := by
    rw [forcedRank, Nat.card_eq_fintype_card]; omega
  have hcard := Fintype.card_congr (componentColorEquiv G (Fin q))
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hcount : (∑ c : V → Fin q, if respects G c then (1 : ℝ) else 0) =
      (Fintype.card {c : V → Fin q // respects G c} : ℝ) := by
    simp [Fintype.card_subtype]
  unfold avg
  rw [hcount, hcard, Fintype.card_fun, Fintype.card_fin, hd, pow_add]
  push_cast
  have hpos : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- The probability formula with the edge count of an arbitrary spanning forest of the constraints. -/
theorem spanning_forest_mass (F : SimpleGraph V) (hf : F.IsAcyclic) (hsub : F ≤ G)
    (hspan : ∀ ⦃x y⦄, G.Adj x y → F.Reachable x y) (q : ℕ) (hq : 0 < q) :
    avg (fun c : V → Fin q => if respects G c then (1 : ℝ) else 0) =
      ((q : ℝ) ^ F.edgeFinset.card)⁻¹ := by
  have hc (c : V → Fin q) : respects G c ↔ respects F c := by
    constructor
    · exact fun hg _ _ e => hg (hsub e)
    · intro hh x y e
      obtain ⟨p⟩ := hspan e
      exact respects_walk F hh p
  simp_rw [hc]
  rw [equality_mass F q hq, forest_rank F hf]

/-- Further color restrictions, including all unequal-root requirements, can only lower this mass. -/
def colorMask {q : ℕ} (extra : (V → Fin q) → Prop) (c : V → Fin q) : ℝ :=
  @ite ℝ (respects G c ∧ extra c) (Classical.propDecidable _) 1 0

theorem abs_colorMass_le (q : ℕ) (hq : 0 < q) (extra : (V → Fin q) → Prop) :
    |avg (colorMask G extra)| ≤ ((q : ℝ) ^ forcedRank G)⁻¹ := by
  classical
  rw [← equality_mass G q hq]
  have hnn : 0 ≤ avg (colorMask G extra) := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by simp [colorMask]; positivity) (by positivity)
  rw [abs_of_nonneg hnn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro c _
  by_cases h : respects G c <;> by_cases hx : extra c <;> simp [colorMask, h, hx]

variable {J P : Type*} [Fintype J] [Fintype P]
open PlantedColoring.Fourier (sign)

/-- The pilot contribution of each component, recorded by multiplicities of the actual signs. -/
def pilotProduct (m : P → ℕ) (z : P → Bool) : ℝ := ∏ p, sign (z p) ^ m p

theorem pilot_expectation (m : P → ℕ) :
    avg (pilotProduct m) = if ∀ p, Even (m p) then (1 : ℝ) else 0 := by
  unfold pilotProduct
  rw [avg_pi (fun p z => sign z ^ m p)]
  have h (p : P) : avg (fun z : Bool => sign z ^ m p) =
      if Even (m p) then (1 : ℝ) else 0 := by
    by_cases he : Even (m p)
    · norm_num [avg, Fintype.univ_bool, sign, he, he.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp he
      simp [avg, Fintype.univ_bool, sign, he, ho.neg_one_pow]
  simp_rw [h]
  by_cases he : ∀ p, Even (m p)
  · simp [he]
  · obtain ⟨p, hp⟩ := not_forall.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp), if_neg he]

variable {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- Factors have independent local variables (the base colors) and the same ambient pilot array. -/
def blockMoment (f : (j : J) → X j → ℝ) (m : J → P → ℕ) (b : Finset J) : ℝ :=
  avg (fun x : ((j : J) → X j) × (P → Bool) =>
    ∏ j ∈ b, (f j (x.1 j) * pilotProduct (m j) x.2))

private theorem partial_avg_pi (f : (j : J) → X j → ℝ) (b : Finset J) :
    avg (fun x : (j : J) → X j => ∏ j ∈ b, f j (x j)) = ∏ j ∈ b, avg (f j) := by
  have he (x : (j : J) → X j) : (∏ j ∈ b, f j (x j)) =
      ∏ j, (if j ∈ b then f j (x j) else 1) := by
    simp
  simp_rw [he]
  rw [avg_pi (fun j x => if j ∈ b then f j x else 1)]
  have ha (j : J) : avg (fun x => if j ∈ b then f j x else 1) =
      if j ∈ b then avg (f j) else 1 := by by_cases hj : j ∈ b <;> simp [hj, avg_one]
  simp [ha]

theorem block_expectation (f : (j : J) → X j → ℝ) (m : J → P → ℕ) (b : Finset J) :
    blockMoment f m b = (∏ j ∈ b, avg (f j)) *
      (if ∀ p, Even (∑ j ∈ b, m j p) then 1 else 0) := by
  unfold blockMoment
  have he (z : P → Bool) : (∏ j ∈ b, pilotProduct (m j) z) =
      pilotProduct (fun p => ∑ j ∈ b, m j p) z := by
    simp only [pilotProduct, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
  simp only [Finset.prod_mul_distrib, he]
  rw [avg_prod (fun x : (j : J) → X j => ∏ j ∈ b, f j (x j))
    (pilotProduct (fun p => ∑ j ∈ b, m j p)), partial_avg_pi, pilot_expectation]

abbrev Partition (J : Type*) [Fintype J] := Finpartition (Finset.univ : Finset J)

def cumulant (mom : Finset J → ℝ) : ℝ :=
  ∑ π : Partition J, (-1 : ℝ) ^ (π.parts.card - 1) * (π.parts.card - 1).factorial *
    ∏ b ∈ π.parts, mom b

private def rep (π : Partition J) (j : J) : J :=
  (π.part_nonempty.2 (Finset.mem_univ j)).choose

private theorem rep_eq_iff (π : Partition J) (i j : J) :
    rep π i = rep π j ↔ i ∈ π.part j := by
  have hr (v : J) : rep π v ∈ π.part v :=
    (π.part_nonempty.2 (Finset.mem_univ v)).choose_spec
  rw [π.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  constructor
  · intro h
    exact π.eq_of_mem_parts (π.part_mem.2 (Finset.mem_univ i))
      (π.part_mem.2 (Finset.mem_univ j)) (hr i) (h ▸ hr j)
  · intro hh
    unfold rep
    congr 1
    rw [hh]

/-- A partition is determined by the map sending every element to a representative of its part. -/
theorem partition_count : Fintype.card (Partition J) ≤ Fintype.card J ^ Fintype.card J := by
  have hi : Function.Injective (rep (J := J)) := by
    intro π ρ hh
    have hv (j : J) : π.part j = ρ.part j := by
      ext i
      rw [← rep_eq_iff, ← rep_eq_iff, hh]
    have inc (π ρ : Partition J) (h : ∀ j, π.part j = ρ.part j) : π.parts ⊆ ρ.parts := by
      intro b hb
      obtain ⟨j, hj⟩ := π.nonempty_of_mem_parts hb
      rw [← π.part_eq_of_mem hb hj, h j]
      exact ρ.part_mem.2 (Finset.mem_univ j)
    apply Finpartition.ext
    exact Finset.Subset.antisymm (inc π ρ hv) (inc ρ π (fun j => (hv j).symm))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective rep hi

private theorem flatten (π : Partition J) {R : Type*} [CommMonoid R] (a : J → R) :
    (∏ b ∈ π.parts, ∏ j ∈ b, a j) = ∏ j, a j := by
  simpa only [id_eq, π.biUnion_parts] using
    (Finset.prod_biUnion (f := a) π.supIndep.pairwiseDisjoint).symm

private theorem flatten_sum (π : Partition J) (a : J → ℕ) :
    (∑ b ∈ π.parts, ∑ j ∈ b, a j) = ∑ j, a j := by
  simpa only [id_eq, π.biUnion_parts] using
    (Finset.sum_biUnion (f := a) π.supIndep.pairwiseDisjoint).symm

/-- Nonzero cumulants require every shared sign to occur globally an even number of times. -/
theorem even_of_cumulant_ne_zero (f : (j : J) → X j → ℝ) (m : J → P → ℕ)
    (h : cumulant (blockMoment f m) ≠ 0) (p : P) : Even (∑ j, m j p) := by
  contrapose! h
  unfold cumulant
  apply Finset.sum_eq_zero
  intro π _
  suffices hz : ∃ b ∈ π.parts, ¬ ∀ t, Even (∑ j ∈ b, m j t) by
    obtain ⟨b, hb, hodd⟩ := hz
    rw [Finset.prod_eq_zero hb (by simp [block_expectation, hodd]), mul_zero]
  by_contra! he
  apply h
  rw [← flatten_sum π (fun j => m j p)]
  choose k hk using fun b hb => he b hb p
  let y := fun b => if hb : b ∈ π.parts then k b hb else 0
  refine ⟨∑ b ∈ π.parts, y b, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb => by simpa [y, hb] using hk b hb

/-- An explicit finite-degree absolute bound, before summing over labeled diagrams. -/
theorem cumulant_bound (f : (j : J) → X j → ℝ) (m : J → P → ℕ) :
    |cumulant (blockMoment f m)| ≤
      (Fintype.card J ^ Fintype.card J : ℕ) * (Fintype.card J).factorial *
        ∏ j, |avg (f j)| := by
  let h := Fintype.card J
  have hn : 0 ≤ ∏ j, |avg (f j)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hπ (π : Partition J) : |∏ b ∈ π.parts, blockMoment f m b| ≤ ∏ j, |avg (f j)| := by
    rw [Finset.abs_prod, ← flatten π (fun j => |avg (f j)|)]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro b _
    rw [block_expectation, abs_mul, Finset.abs_prod]
    split <;> simp [Finset.prod_nonneg fun j (_ : j ∈ b) => abs_nonneg (avg (f j))]
  unfold cumulant
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π : Partition J, (h.factorial : ℝ) * ∏ j, |avg (f j)| := by
      apply Finset.sum_le_sum
      intro π _
      have hc := π.card_parts_le_card
      have hw : (π.parts.card - 1).factorial ≤ h.factorial :=
        Nat.factorial_le (by dsimp [h]; simpa using (Nat.sub_le π.parts.card 1).trans hc)
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hw) (hπ π) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast partition_count (J := J))
        (mul_nonneg (by positivity) hn)

variable {U : J → Type*} [∀ j, Fintype (U j)]

/-- Local color masks incorporate the actual scalar of each forced, single-pilot, or insertion choice. -/
def colorFactor (q : ℕ) (graphs : (j : J) → SimpleGraph (U j))
    (extra : (j : J) → (U j → Fin q) → Prop) (coeff : J → ℝ)
    (j : J) (c : U j → Fin q) : ℝ := coeff j * colorMask (graphs j) (extra j) c

/-- Each forced rank and each insertion cost contributes its own inverse power of q. -/
theorem labeled_cumulant_bound (q : ℕ) (hq : 0 < q) (graphs : (j : J) → SimpleGraph (U j))
    (extra : (j : J) → (U j → Fin q) → Prop) (coeff weight : J → ℝ)
    (cost : J → ℕ) (m : J → P → ℕ)
    (hc : ∀ j, |coeff j| ≤ weight j / (q : ℝ) ^ cost j) :
    |cumulant (blockMoment (colorFactor q graphs extra coeff) m)| ≤
      (Fintype.card J ^ Fintype.card J : ℕ) * (Fintype.card J).factorial *
      (∏ j, weight j) / (q : ℝ) ^ (∑ j, (forcedRank (graphs j) + cost j)) := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hb (j : J) : |avg (colorFactor q graphs extra coeff j)| ≤
      weight j / (q : ℝ) ^ (forcedRank (graphs j) + cost j) := by
    unfold colorFactor
    rw [avg_mul, abs_mul]
    have hw : 0 ≤ weight j / (q : ℝ) ^ cost j := (abs_nonneg _).trans (hc j)
    have ht := mul_le_mul (hc j) (abs_colorMass_le (graphs j) q hq (extra j)) (abs_nonneg _) hw
    simpa [div_eq_mul_inv, pow_add, mul_comm, mul_left_comm, mul_assoc] using ht
  have hp := Finset.prod_le_prod (s := Finset.univ) (fun j _ => abs_nonneg _)
    (fun j _ => hb j)
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] at hp
  refine (cumulant_bound (colorFactor q graphs extra coeff) m).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Summing the possible external vertex names cancels the two units of rank per external vertex. -/
theorem cost_of_external_names (q n r w v h : ℕ) (hq : 0 < q) (hn : n ≤ q ^ 2)
    (hr : v + 2 * w + h ≤ r + 2) :
    (n : ℝ) ^ w / (q : ℝ) ^ r ≤ (q : ℝ) ^ 2 / (q : ℝ) ^ (v + h) := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (pow_pos hpos _) (pow_pos hpos _)]
  calc
    (n : ℝ) ^ w * (q : ℝ) ^ (v + h) ≤ ((q : ℝ) ^ 2) ^ w * (q : ℝ) ^ (v + h) := by
      gcongr
      exact_mod_cast hn
    _ = (q : ℝ) ^ (2 * w + (v + h)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (q : ℝ) ^ (2 + r) := pow_le_pow_right₀ h1 (by omega)
    _ = _ := pow_add _ _ _

/-- At most n^w injections of w distinct external vertices into an n-element host. -/
theorem external_label_count (n w : ℕ) (labels : Finset (Fin w ↪ Fin n)) :
    labels.card ≤ n^w := by
  refine labels.card_le_univ.trans ?_
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective (fun f : Fin w ↪ Fin n => (f : Fin w → Fin n))
      DFunLike.coe_injective

section GraphIncidence

open PlantedColoring.Incidence
variable {Host Copy Group : Type*} [Fintype Host] [Fintype Copy] [Fintype Group]

/-- Count each actual unordered pilot edge in its component of origin, including repeated copies. -/
def pilotMultiplicity (owner : Copy → J) (pilot : Copy → SimpleGraph Host)
    (singles : J → Sym2 Host → ℕ) (j : J) (e : Sym2 Host) : ℕ :=
  singles j e + ((Finset.univ.filter fun c => e ∈ (pilot c).edgeSet).filter
    (fun c => owner c = j)).card

def insertionCost (owner : Copy → J) (vertices : Copy → Finset Host) (j : J) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c => owner c = j), ((vertices c).card - 1)

/-- A surviving term supplies the cross-group parity hypothesis of the incidence theorem
from its actual unordered pilot signs. The forced edges are the disjoint union of the
base-component forests; the insertion costs are assigned to their owners. -/
theorem surviving_connected_rank (graphs : (j : J) → SimpleGraph (U j))
    (forest : ∀ j, (graphs j).IsAcyclic) (owner : Copy → J) (vertices : Copy → Finset Host)
    (start finish : (Σ j, (graphs j).edgeSet) → Host) (group : Host → Group)
    (pilot : Copy → SimpleGraph Host) [∀ c, DecidableRel (pilot c).Adj]
    (singles : J → Sym2 Host → ℕ) (f : (j : J) → X j → ℝ)
    (nonzero : cumulant (blockMoment f (pilotMultiplicity owner pilot singles)) ≠ 0)
    (base : Host) (onto : Function.Surjective group)
    (nonemptyCopy : ∀ c, (vertices c).Nonempty)
    (forcedGroup : ∀ e, group (start e) = group (finish e))
    (within : ∀ c x y, x ∈ vertices c → y ∈ vertices c → (pilot c).Reachable x y)
    (ends : ∀ c x y, (pilot c).Adj x y → x ∈ vertices c ∧ y ∈ vertices c)
    (noCrossSingle : ∀ x y, group x ≠ group y → ∀ j, singles j s(x,y) = 0)
    (connected : Connected (diagTail vertices start) (diagHead vertices finish))
    (v w : ℕ) (hHost : Fintype.card Host = v+w)
    (hGroup : Fintype.card Group = Fintype.card J + w) :
    v + 2*w + Fintype.card J ≤
      (∑ j, (forcedRank (graphs j) + insertionCost owner vertices j)) + 2 := by
  have parity (x y : Host) (hxy : group x ≠ group y) :
      Even ((Finset.univ.filter fun c => (pilot c).Adj x y).card) := by
    have hp := even_of_cumulant_ne_zero f _ nonzero s(x,y)
    let s := Finset.univ.filter (fun c => (pilot c).Adj x y)
    have count := Finset.sum_card_fiberwise_eq_card_filter s (Finset.univ : Finset J) owner
    simp only [Finset.mem_univ, Finset.filter_true] at count
    simpa only [pilotMultiplicity, noCrossSingle x y hxy, zero_add, SimpleGraph.mem_edgeSet,
      ← count, s] using hp
  have bound := diagram_incidence_rank vertices start finish group pilot base onto nonemptyCopy
    forcedGroup within ends parity connected
  have hs := incidence_rank_substitution bound hHost hGroup
  rw [Fintype.card_sigma] at hs
  simp_rw [← SimpleGraph.edgeFinset_card, ← fun j => forest_rank _ (forest j)] at hs
  have hcost := Finset.sum_fiberwise (Finset.univ : Finset Copy) owner
    (fun c => (vertices c).card - 1)
  simpa only [insertionCost, Finset.sum_add_distrib, hcost] using hs

end GraphIncidence

/-- Aggregate any family of labelings of a fixed shape. The rank hypothesis is needed
only for terms whose cumulant survives. The constants keep the component partition count explicit. -/
theorem aggregate_labeled_cumulants {L : Type*} (labels : Finset L)
    (q n v w : ℕ) (hq : 0 < q) (hnpos : 0 < n) (hn : n ≤ q^2)
    (hlabels : labels.card ≤ n^w) (graphs : L → (j : J) → SimpleGraph (U j))
    (extra : L → (j : J) → (U j → Fin q) → Prop) (coeff : L → J → ℝ)
    (cost : L → J → ℕ) (m : L → J → P → ℕ) (weight : J → ℝ)
    (hw : ∀ j, 0 ≤ weight j)
    (hc : ∀ l ∈ labels, ∀ j, |coeff l j| ≤ weight j / (q : ℝ) ^ cost l j)
    (term : L → ℝ)
    (hterm : ∀ l ∈ labels,
      term l = cumulant (blockMoment (colorFactor q (graphs l) (extra l) (coeff l)) (m l)))
    (hrank : ∀ l ∈ labels, term l ≠ 0 →
      v + 2*w + Fintype.card J ≤ (∑ j, (forcedRank (graphs l j) + cost l j)) + 2) :
    |∑ l ∈ labels, term l| ≤
      ((Fintype.card J ^ Fintype.card J : ℕ) * (Fintype.card J).factorial * ∏ j, weight j)
        * ((q : ℝ)^2 / (q : ℝ)^(v + Fintype.card J)) := by
  let K : ℝ := (Fintype.card J ^ Fintype.card J : ℕ) *
    (Fintype.card J).factorial * ∏ j, weight j
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hw j)
  let target : ℝ := K * ((q : ℝ)^2 / (q : ℝ)^(v + Fintype.card J))
  have htarget : 0 ≤ target := mul_nonneg hK (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hpow := pow_pos hn' w
  have hsingle (l : L) (hl : l ∈ labels) : |term l| ≤ target / (n : ℝ)^w := by
    by_cases hz : term l = 0
    · simpa [hz] using div_nonneg htarget hpow.le
    · have h1 := labeled_cumulant_bound q hq (graphs l) (extra l) (coeff l) weight
          (cost l) (m l) (hc l hl)
      rw [← hterm l hl] at h1
      have h2 := cost_of_external_names q n _ w v _ hq hn (hrank l hl hz)
      apply (le_div_iff₀ hpow).2
      refine (mul_le_mul_of_nonneg_right h1 hpow.le).trans ?_
      change K / _ * (n : ℝ)^w ≤ target
      simpa only [target, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left h2 hK
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hsingle).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (labels.card : ℝ) * (target / (n : ℝ)^w) ≤ target
  calc
    _ ≤ (n : ℝ)^w * (target / (n : ℝ)^w) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlabels) (div_nonneg htarget hpow.le)
    _ = _ := by field_simp

end PlantedColoring.DiagramMoments
