import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting independent sets in a finite graph. Graphs are encoded by sets of
two-element sets, so a fair Erdős–Rényi graph is uniform on their powerset. -/

namespace PlantedColoring.IndependentSets

open Finset
open scoped BigOperators

abbrev Vertices (n : ℕ) := Finset (Fin n)
abbrev EdgeSet (n : ℕ) := Finset (Vertices n)

def pairs {n : ℕ} (S : Vertices n) : EdgeSet n := S.powersetCard 2

def allEdges (n : ℕ) : EdgeSet n := pairs univ

def graph {n : ℕ} (G : EdgeSet n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ({x, y} : Vertices n) ∈ G
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [Finset.pair_comm y x] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

def sizeSets (n r : ℕ) : Finset (Vertices n) := univ.powersetCard r

def independentFamily {n : ℕ} (r : ℕ) (G : EdgeSet n) : Finset (Vertices n) :=
  (sizeSets n r).filter fun S => Disjoint G (pairs S)

def count {n : ℕ} (r : ℕ) (G : EdgeSet n) : ℕ := (independentFamily r G).card

/-- A supporting line for the binomial coefficients as a function of the upper index. -/
private theorem choose_tangent (s t b : ℕ) :
    s.choose (b+1) + t * s.choose b ≤ t.choose (b+1) + s * s.choose b := by
  rcases le_total s t with h | h
  · induction h with
    | refl => rfl
    | @step t h ih =>
      rw [Nat.choose_succ_succ', Nat.succ_mul]
      have := Nat.choose_le_choose b h
      omega
  · induction h using Nat.decreasingInduction with
    | self => rfl
    | of_succ t h ih =>
      rw [Nat.choose_succ_succ', Nat.succ_mul] at ih
      have := Nat.choose_le_choose b h.le
      omega

/-- Discrete convexity, allowing unequal or empty color classes. -/
theorem balanced_choose (k r : ℕ) (sizes : Fin k → ℕ) (hr : 0 < r) :
    k * ((∑ i, sizes i) / k).choose r ≤ ∑ i, (sizes i).choose r := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let s := (∑ i, sizes i) / k
  let d := s.choose b
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin k)))
    (fun i _ => choose_tangent s (sizes i) b)
  change (∑ i : Fin k, (s.choose (b+1) + sizes i * d)) ≤
    ∑ i : Fin k, ((sizes i).choose (b+1) + s * d) at h
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul] at h
  have hs : k * s ≤ ∑ i, sizes i := by
    simpa [s, Nat.mul_comm] using Nat.div_mul_le_self (∑ i, sizes i) k
  have hd : k * (s * d) ≤ (∑ i, sizes i) * d := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right d hs
  change k * s.choose (b+1) + (∑ i, sizes i) * d ≤
    (∑ i, (sizes i).choose (b+1)) + k * (s*d) at h
  change k * s.choose (b+1) ≤ ∑ i, (sizes i).choose (b+1)
  omega

private def fiber {n k : ℕ} (c : Fin n → Fin k) (i : Fin k) : Vertices n :=
  univ.filter fun v => c v = i

/-- Each proper coloring certifies the threshold used in the paper. -/
theorem count_ge_of_coloring {n k r : ℕ} {G : EdgeSet n}
    (c : (graph G).Coloring (Fin k)) (hr : 0 < r) :
    k * (n / k).choose r ≤ count r G := by
  classical
  let A (i : Fin k) := (fiber c i).powersetCard r
  have hd : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint A := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro S hiS hjS
    obtain ⟨Si, Sr⟩ := Finset.mem_powersetCard.mp hiS
    obtain ⟨Sj, _⟩ := Finset.mem_powersetCard.mp hjS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Sr ▸ hr)
    exact hij ((Finset.mem_filter.mp (Si hv)).2.symm.trans (Finset.mem_filter.mp (Sj hv)).2)
  have hsub : univ.biUnion A ⊆ independentFamily r G := by
    intro S hS
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hS
    obtain ⟨hSi, hrS⟩ := mem_powersetCard.mp hi
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hrS⟩, disjoint_left.mpr ?_⟩
    intro e he hp
    obtain ⟨hes, htwo⟩ := mem_powersetCard.mp hp
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp htwo
    have hcol := c.valid (show (graph G).Adj x y from ⟨hxy, he⟩)
    exact hcol ((mem_filter.mp (hSi (hes (by simp)))).2.trans
      (mem_filter.mp (hSi (hes (by simp)))).2.symm)
  have hsum : (∑ i, (fiber c i).card) = n := by
    simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin n)) (univ : Finset (Fin k)) (fun v => c v)
  calc
    k * (n / k).choose r ≤ ∑ i, (fiber c i).card.choose r := by
      simpa only [hsum] using balanced_choose k r (fun i => (fiber c i).card) hr
    _ = (univ.biUnion A).card := by simp [Finset.card_biUnion hd, A, card_powersetCard]
    _ ≤ count r G := Finset.card_le_card hsub

private theorem pairs_subset {n : ℕ} (S : Vertices n) : pairs S ⊆ allEdges n :=
  powersetCard_mono (subset_univ _)

private theorem pairs_inter {n : ℕ} (S T : Vertices n) :
    pairs (S ∩ T) = pairs S ∩ pairs T := by
  ext e
  simp only [pairs, mem_powersetCard, mem_inter, Finset.subset_inter_iff]
  tauto

private theorem sum_avoid {n : ℕ} (F : EdgeSet n) (hF : F ⊆ allEdges n) :
    (∑ G ∈ (allEdges n).powerset, if Disjoint G F then 1 else 0) =
      2 ^ (n.choose 2 - F.card) := by
  have hs : ((allEdges n).powerset.filter fun G => Disjoint G F) =
      ((allEdges n) \ F).powerset := by
    ext G
    simp only [mem_filter, mem_powerset, subset_sdiff]
  rw [Finset.sum_boole, hs, card_powerset, card_sdiff_of_subset hF]
  simp [allEdges, pairs, card_powersetCard]

private def indicator {n : ℕ} (G : EdgeSet n) (S : Vertices n) : ℕ :=
  if Disjoint G (pairs S) then 1 else 0

private theorem count_eq_sum {n : ℕ} (r : ℕ) (G : EdgeSet n) :
    count r G = ∑ S ∈ sizeSets n r, indicator G S := by
  simp [count, independentFamily, indicator]

/-- Total over uniform labeled graphs. Dividing by the number of graphs
gives the first moment. -/
theorem first_moment_total (n r : ℕ) :
    (∑ G ∈ (allEdges n).powerset, count r G) =
      n.choose r * 2 ^ (n.choose 2 - r.choose 2) := by
  simp_rw [count_eq_sum]
  rw [sum_comm]
  calc
    _ = ∑ _S ∈ sizeSets n r, 2 ^ (n.choose 2 - r.choose 2) := by
      apply sum_congr rfl
      intro S hS
      have hc := (mem_powersetCard.mp hS).2
      simpa [indicator, pairs, card_powersetCard, hc] using sum_avoid (pairs S) (pairs_subset S)
    _ = _ := by simp [sizeSets, card_powersetCard]

private theorem pair_total {n r : ℕ} (S T : Vertices n)
    (hS : S ∈ sizeSets n r) (hT : T ∈ sizeSets n r) :
    (∑ G ∈ (allEdges n).powerset, indicator G S * indicator G T) =
      2 ^ (n.choose 2 - (2 * r.choose 2 - (S ∩ T).card.choose 2)) := by
  have hi (G : EdgeSet n) : indicator G S * indicator G T =
      if Disjoint G (pairs S ∪ pairs T) then 1 else 0 := by
    by_cases hs : Disjoint G (pairs S) <;> by_cases ht : Disjoint G (pairs T) <;>
      simp [indicator, Finset.disjoint_union_right, hs, ht]
  simp_rw [hi]
  rw [sum_avoid _ (union_subset (pairs_subset S) (pairs_subset T))]
  have hc := card_union_add_card_inter (pairs S) (pairs T)
  rw [← pairs_inter] at hc
  simp only [pairs, card_powersetCard, (mem_powersetCard.mp hS).2,
    (mem_powersetCard.mp hT).2] at hc
  have he : (pairs S ∪ pairs T).card = 2 * r.choose 2 - (S ∩ T).card.choose 2 := by
    change (S.powersetCard 2 ∪ T.powersetCard 2).card = _
    omega
  rw [he]

/-- Exact finite second moment, before division by the number of graphs.
The exponent for a pair of sets depends only on their overlap. -/
theorem second_moment_total (n r : ℕ) :
    (∑ G ∈ (allEdges n).powerset, (count r G)^2) =
      ∑ S ∈ sizeSets n r, ∑ T ∈ sizeSets n r,
        2 ^ (n.choose 2 - (2 * r.choose 2 - (S ∩ T).card.choose 2)) := by
  simp_rw [pow_two, count_eq_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm]
  exact sum_congr rfl fun T hT => pair_total S T hS hT

/-- The coordinate indexed by a pair is its edge-presence indicator. -/
noncomputable def countPolynomial (n r : ℕ) : MvPolynomial (Vertices n) ℚ :=
  ∑ S ∈ sizeSets n r, ∏ e ∈ pairs S, (1 - MvPolynomial.X e)

theorem degree_countPolynomial (n r : ℕ) :
    (countPolynomial n r).totalDegree ≤ r.choose 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro S hS
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _e ∈ pairs S, 1 := Finset.sum_le_sum fun e _ =>
      (MvPolynomial.totalDegree_sub (1 : MvPolynomial (Vertices n) ℚ) (MvPolynomial.X e)).trans
        (by simp)
    _ = _ := by simp [pairs, card_powersetCard, (mem_powersetCard.mp hS).2]

def edgeValue {n : ℕ} (G : EdgeSet n) (e : Vertices n) : ℚ := if e ∈ G then 1 else 0

theorem eval_countPolynomial {n : ℕ} (r : ℕ) (G : EdgeSet n) :
    MvPolynomial.eval (edgeValue G) (countPolynomial n r) = (count r G : ℚ) := by
  classical
  rw [countPolynomial, map_sum, count_eq_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  simp only [map_prod, map_sub, map_one, MvPolynomial.eval_X]
  by_cases h : Disjoint G (pairs S)
  · simp only [indicator, if_pos h, Nat.cast_one]
    exact prod_eq_one fun e he => by
      have hnot : e ∉ G := fun hg => disjoint_left.mp h hg he
      simp [edgeValue, hnot]
  · obtain ⟨e, hG, he⟩ := Finset.not_disjoint_iff.mp h
    simp only [indicator, if_neg h, Nat.cast_zero]
    exact prod_eq_zero he (by simp [edgeValue, hG])

/-- Finite threshold certificate, with its numerator polynomial and the exact
sum of its squared values over the null graph distribution. -/
theorem finite_certificate (n k r : ℕ) (hr : 0 < r) :
    let B := k * (n / k).choose r
    (countPolynomial n r).totalDegree ≤ r.choose 2 ∧
    (∀ G : EdgeSet n, (graph G).Colorable k →
      (B : ℚ) ≤ MvPolynomial.eval (edgeValue G) (countPolynomial n r)) ∧
    (∑ G ∈ (allEdges n).powerset, (MvPolynomial.eval (edgeValue G) (countPolynomial n r))^2) =
      ∑ S ∈ sizeSets n r, ∑ T ∈ sizeSets n r,
        (2:ℚ) ^ (n.choose 2 - (2 * r.choose 2 - (S ∩ T).card.choose 2)) := by
  refine ⟨degree_countPolynomial n r, ?_, ?_⟩
  · rintro G ⟨c⟩
    rw [eval_countPolynomial]
    exact_mod_cast count_ge_of_coloring c hr
  · simp_rw [eval_countPolynomial]
    exact_mod_cast second_moment_total n r

/-- Uniform expectation on all labeled simple graphs (each potential edge is
present independently with probability one half). -/
def nullMean (n : ℕ) (f : EdgeSet n → ℚ) : ℚ :=
  (∑ G ∈ (allEdges n).powerset, f G) / (2 : ℚ) ^ n.choose 2

private theorem pair_exponents {n r : ℕ} {S T : Vertices n}
    (hS : S ∈ sizeSets n r) (hT : T ∈ sizeSets n r) :
    n.choose 2 - (2 * r.choose 2 - (S ∩ T).card.choose 2) + 2 * r.choose 2 =
      (S ∩ T).card.choose 2 + n.choose 2 := by
  have h := card_union_add_card_inter (pairs S) (pairs T)
  rw [← pairs_inter] at h
  have hu := Finset.card_le_card (union_subset (pairs_subset S) (pairs_subset T))
  simp only [allEdges, pairs, card_powersetCard, card_univ, Fintype.card_fin,
    (mem_powersetCard.mp hS).2, (mem_powersetCard.mp hT).2] at h hu
  omega

/-- Exact overlap formula for the null second moment, without a restriction
on the relation between `r` and `n`. -/
theorem null_second_moment (n r : ℕ) :
    nullMean n (fun G => (count r G : ℚ)^2) =
      (∑ S ∈ sizeSets n r, ∑ T ∈ sizeSets n r, (2 : ℚ) ^ (S ∩ T).card.choose 2) /
        (2 : ℚ) ^ (2 * r.choose 2) := by
  unfold nullMean
  apply (div_eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
    (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).mpr
  have hs : (∑ G ∈ (allEdges n).powerset, (count r G : ℚ)^2) =
      ∑ S ∈ sizeSets n r, ∑ T ∈ sizeSets n r,
        (2:ℚ) ^ (n.choose 2 - (2 * r.choose 2 - (S ∩ T).card.choose 2)) := by
    exact_mod_cast second_moment_total n r
  rw [hs]
  simp only [Finset.sum_mul, ← pow_add]
  exact sum_congr rfl fun _S hS => sum_congr rfl fun _T hT =>
    congrArg (fun e : ℕ => (2 : ℚ)^e) (pair_exponents hS hT)

def threshold (n k r : ℕ) : ℕ := k * (n / k).choose r

noncomputable def certificate (n k r : ℕ) : MvPolynomial (Vertices n) ℚ :=
  MvPolynomial.C (threshold n k r : ℚ)⁻¹ * countPolynomial n r

private theorem eval_certificate {n : ℕ} (k r : ℕ) (G : EdgeSet n) :
    MvPolynomial.eval (edgeValue G) (certificate n k r) = (count r G : ℚ) / threshold n k r := by
  simp [certificate, eval_countPolynomial, div_eq_inv_mul]

/-- The normalized certificate of Section 4 and its exact null squared norm. -/
theorem normalized_certificate (n k r : ℕ) (hr : 0 < r) (hB : 0 < threshold n k r) :
    (certificate n k r).totalDegree ≤ r.choose 2 ∧
    (∀ G : EdgeSet n, (graph G).Colorable k →
      1 ≤ MvPolynomial.eval (edgeValue G) (certificate n k r)) ∧
    nullMean n (fun G => (MvPolynomial.eval (edgeValue G) (certificate n k r))^2) =
      (∑ S ∈ sizeSets n r, ∑ T ∈ sizeSets n r, (2 : ℚ) ^ (S ∩ T).card.choose 2) /
        ((2 : ℚ) ^ (2 * r.choose 2) * (threshold n k r : ℚ)^2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using degree_countPolynomial n r)
  · rintro G ⟨c⟩
    rw [eval_certificate, one_le_div (by exact_mod_cast hB)]
    exact_mod_cast count_ge_of_coloring c hr
  · simp_rw [eval_certificate, div_pow]
    calc
      _ = nullMean n (fun G => (count r G : ℚ)^2) / (threshold n k r : ℚ)^2 := by
        simp only [nullMean, ← Finset.sum_div]
        ring
      _ = _ := by rw [null_second_moment, div_div]

/-- Union bound over the `j`-sets in the fixed set `S`. -/
theorem overlap_tail {n r j : ℕ} {S : Vertices n} (hS : S ∈ sizeSets n r) (hj : j ≤ r) :
    ((sizeSets n r).filter fun T => j ≤ (S ∩ T).card).card ≤
      r.choose j * (n-j).choose (r-j) := by
  let contains (U : Vertices n) := (sizeSets n r).filter (U ⊆ ·)
  have hs : ((sizeSets n r).filter fun T => j ≤ (S ∩ T).card) ⊆
      (S.powersetCard j).biUnion contains := by
    intro T hT
    obtain ⟨hT, hjT⟩ := mem_filter.mp hT
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq hjT
    exact mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨hU.trans inter_subset_left, hcard⟩,
      mem_filter.mpr ⟨hT, hU.trans inter_subset_right⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ U ∈ S.powersetCard j, (contains U).card := card_biUnion_le
    _ = ∑ _U ∈ S.powersetCard j, (n-j).choose (r-j) := by
      apply sum_congr rfl
      intro U hU
      have hu := (mem_powersetCard.mp hU).2
      simpa [contains, sizeSets, hu] using
        card_filter_powersetCard_subset U (univ : Vertices n) r (subset_univ _) (hu ▸ hj)
    _ = _ := by simp [card_powersetCard, (mem_powersetCard.mp hS).2]

/-- A fixed `j`-set is contained in a uniform `r`-set with probability at
most `(r/n)^j`. Successive draws are without replacement. -/
theorem containment_bound {n r j : ℕ} (hrn : r ≤ n) (hn : 0 < n) (hjr : j ≤ r) :
    ((n-j).choose (r-j) : ℚ) ≤ (n.choose r : ℚ) * ((r:ℚ)/n)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j < r := by omega
    have hm : 0 < n-j := by omega
    have hnq : (0:ℚ) < n := by exact_mod_cast hn
    have hmq : (0:ℚ) < (n-j : ℕ) := by exact_mod_cast hm
    have hratio : ((r-j : ℕ) : ℚ) / (n-j : ℕ) ≤ (r:ℚ)/n := by
      apply (div_le_div_iff₀ hmq hnq).mpr
      have hmj : ((n-j : ℕ):ℚ) + j = n := by exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ n)
      have htj : ((r-j : ℕ):ℚ) + j = r := by exact_mod_cast Nat.sub_add_cancel hj.le
      have hmt : ((r-j : ℕ):ℚ) ≤ (n-j : ℕ) := by exact_mod_cast Nat.sub_le_sub_right hrn j
      rw [← hmj, ← htj]
      nlinarith [mul_nonneg (sub_nonneg.mpr hmt) (show (0:ℚ) ≤ j by positivity)]
    have hn1 : n-(j+1)+1 = n-j := by omega
    have hr1 : r-(j+1)+1 = r-j := by omega
    have hrec := Nat.add_one_mul_choose_eq (n-(j+1)) (r-(j+1))
    rw [hn1, hr1] at hrec
    have heq : ((n-(j+1)).choose (r-(j+1)) : ℚ) =
        ((n-j).choose (r-j) : ℚ) * (((r-j : ℕ):ℚ)/(n-j : ℕ)) := by
      rw [← mul_div_assoc, eq_div_iff hmq.ne', mul_comm]
      exact_mod_cast hrec
    rw [heq, pow_succ, ← mul_assoc]
    exact mul_le_mul (ih hj.le) hratio (by positivity) (by positivity)

private theorem overlap_weight {r j A : ℕ} (hj : j ≤ r) (hA : 2^(r-1) ≤ A^2) :
    2 ^ j.choose 2 ≤ A^j := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    _ = 2 ^ (j.choose 2 * 2) := (pow_mul ..).symm
    _ ≤ 2 ^ ((r-1)*j) := by
      apply Nat.pow_le_pow_right (by decide)
      have h₁ := Nat.mul_div_le (j*(j-1)) 2
      have h₂ := Nat.mul_le_mul_left j (Nat.sub_le_sub_right hj 1)
      rw [Nat.choose_two_right]
      simpa [Nat.mul_comm] using le_trans h₁ h₂
    _ = (2 ^ (r-1))^j := pow_mul ..
    _ ≤ (A^2)^j := Nat.pow_le_pow_left hA j
    _ = (A^j)^2 := pow_right_comm ..

theorem geom_bound (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (m : ℕ) :
    (∑ j ∈ range m, x^j) ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith [mul_le_mul ih hx' hx (by norm_num : (0:ℚ) ≤ 2)]

/-- A uniform second-moment bound in the small-overlap regime. -/
theorem row_geometric {n r A : ℕ} {S : Vertices n} (hS : S ∈ sizeSets n r)
    (hn : 0 < n) (hrn : r ≤ n) (hA : 2^(r-1) ≤ A^2)
    :
    (∑ T ∈ sizeSets n r, (2 : ℚ) ^ (S ∩ T).card.choose 2) ≤ (n.choose r : ℚ) * ∑ j ∈ range (r+1), ((A:ℚ)*r^2/n)^j := by
  let J (T : Vertices n) := (S ∩ T).card
  have hm : ∀ T ∈ sizeSets n r, J T ∈ range (r+1) := by
    intro T _
    have hv := Finset.card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
    rw [(mem_powersetCard.mp hS).2] at hv
    exact mem_range.mpr (Nat.lt_succ_of_le hv)
  rw [← sum_fiberwise_of_maps_to' hm (fun j => (2:ℚ)^j.choose 2)]
  calc
    _ ≤ ∑ j ∈ range (r+1), (n.choose r : ℚ) * ((A:ℚ)*r^2/n)^j := by
      apply sum_le_sum
      intro j hj
      have hjr := Nat.le_of_lt_succ (mem_range.mp hj)
      have hcard : ((sizeSets n r).filter fun T => J T = j).card ≤
          r.choose j * (n-j).choose (r-j) := by
        apply le_trans (Finset.card_le_card (t := (sizeSets n r).filter fun T => j ≤ J T) ?_)
          (overlap_tail hS hjr)
        intro T hT
        exact mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.ge⟩
      have hc : (((sizeSets n r).filter fun T => J T = j).card : ℚ) ≤
          (r:ℚ)^j * ((n.choose r : ℚ) * ((r:ℚ)/n)^j) := by
        apply le_trans (by exact_mod_cast hcard :
          _ ≤ (r.choose j : ℚ) * ((n-j).choose (r-j) : ℚ))
        exact mul_le_mul (by exact_mod_cast Nat.choose_le_pow r j)
          (containment_bound hrn hn hjr) (by positivity) (by positivity)
      have hw : (2:ℚ)^j.choose 2 ≤ (A:ℚ)^j := by exact_mod_cast overlap_weight hjr hA
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ _ := mul_le_mul hc hw (by positivity) (by positivity)
        _ = _ := by simp only [div_pow, mul_pow, ← pow_mul]; ring
    _ = (n.choose r:ℚ) * ∑ j ∈ range (r+1), ((A:ℚ)*r^2/n)^j := (mul_sum ..).symm


private theorem row_bound {n r A : ℕ} {S : Vertices n} (hS : S ∈ sizeSets n r)
    (hn : 0 < n) (hrn : r ≤ n) (hA : 2^(r-1) ≤ A^2)
    (hρ : (A:ℚ)*r^2/n ≤ 1/2) :
    (∑ T ∈ sizeSets n r, (2:ℚ)^(S ∩ T).card.choose 2) ≤ 2*n.choose r := by
  apply (row_geometric hS hn hrn hA).trans
  rw [mul_comm (2:ℚ)]
  exact mul_le_mul_of_nonneg_left (geom_bound _ (by positivity) hρ _) (by positivity)

/-- For small overlap, the null second moment of the normalized certificate
is at most twice the square of its null mean. -/
theorem certificate_bound {n k r A : ℕ} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hB : 0 < threshold n k r) (hA : 2^(r-1) ≤ A^2) (hρ : (A:ℚ)*r^2/n ≤ 1/2) :
    nullMean n (fun G => (MvPolynomial.eval (edgeValue G) (certificate n k r))^2) ≤
      (2 * (n.choose r : ℚ)^2) / ((2:ℚ)^(2*r.choose 2) * (threshold n k r : ℚ)^2) := by
  rw [(normalized_certificate n k r hr hB).2.2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _S ∈ sizeSets n r, 2*(n.choose r:ℚ) :=
      sum_le_sum fun S hS => row_bound hS hn hrn hA hρ
    _ = _ := by simp [sizeSets, card_powersetCard]; ring

/-- A finite version of the binomial approximation. The factor of two
suffices for separation, and the bound includes the floor in the denominator. -/
theorem binomial_ratio_sharp {n k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hsmall : 2*k*r^2 ≤ n) :
    (1-(k:ℚ)*r^2/n) * (n.choose r : ℚ) ≤ (k:ℚ)^r * ((n/k).choose r : ℚ) := by
  let s := n/k
  let t := s+1-r
  have hkr : k*r ≤ n := by
    apply le_trans _ hsmall
    have hh := Nat.mul_le_mul_left k (Nat.le_pow (by decide : 0 < 2) : r ≤ r^2)
    nlinarith
  have hrs : r ≤ s := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hkr)
  have hn : 0 < n := (Nat.mul_pos hk hr).trans_le hkr
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hrq : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have hs : (n:ℚ) ≤ k * ((s:ℚ)+1) := by
    have hnlt := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (n/k))
    exact_mod_cast (by simpa [s,Nat.mul_comm] using hnlt.le : n ≤ k*(s+1))
  have ht : (t:ℚ) = s+1-(r:ℚ) := by
    simp [t, Nat.cast_sub (by omega : r ≤ s+1)]
  let x : ℚ := k*r/n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxr : (r:ℚ)*x ≤ 1/2 := by
    have hh : (2:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsmall
    dsimp [x]
    rw [← mul_div_assoc, div_le_iff₀ hnq]
    nlinarith
  have hxle : x ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrq) hx]
  have hxt : 1 - x ≤ (k:ℚ)*t/n := by
    dsimp [x]
    rw [sub_div' hnq.ne', div_le_div_iff_of_pos_right hnq, ht]
    linarith
  have hbern : 1 - (r:ℚ)*x ≤ ((k:ℚ)*t/n)^r := by
    calc
      _ = 1+(r:ℚ)*(-x) := by ring
      _ ≤ (1+(-x))^r := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hnq _)] at hbern
  have hfac : (0:ℚ) < r.factorial := by exact_mod_cast Nat.factorial_pos _
  have hx1 : (r:ℚ)*x = (k:ℚ)*r^2/n := by dsimp [x]; ring
  rw [← hx1]
  calc
    _ ≤ (1-(r:ℚ)*x)*((n:ℚ)^r/r.factorial) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div _ _) (by linarith)
    _ ≤ (k:ℚ)^r * ((t:ℚ)^r/r.factorial) := by
      simpa only [div_eq_mul_inv,mul_assoc] using div_le_div_of_nonneg_right hbern hfac.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.pow_le_choose r s) (by positivity)

theorem binomial_ratio {n k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hsmall : 2*k*r^2 ≤ n) :
    (n.choose r : ℚ) ≤ 2 * (k:ℚ)^r * ((n/k).choose r : ℚ) := by
  have h := binomial_ratio_sharp hk hr hsmall
  have hn : 0 < n := (by positivity : 0 < 2*k*r^2).trans_le hsmall
  have hρ : (k:ℚ)*r^2/n ≤ 1/2 := by
    apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
    have hh : (2:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsmall
    linarith
  nlinarith only [h,mul_le_mul_of_nonneg_right hρ (show 0 ≤ (n.choose r:ℚ) by positivity)]

/-- A completely numerical finite-size bound for the manuscript's choice of
radius. The last two conditions express its two logarithmic rounding bounds. -/
theorem exponential_certificate_bound {n k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hsize : 4*k*r^2 ≤ n) (hlower : 4*k^2 ≤ 2^r) (hupper : 2^(r-1) ≤ (2*k)^2) :
    nullMean n (fun G => (MvPolynomial.eval (edgeValue G) (certificate n k r))^2) ≤
      8*(1/4:ℚ)^(r-1) := by
  have hkr : k*r ≤ n := by
    have hh := Nat.mul_le_mul_left k (Nat.le_pow (by decide : 0 < 2) : r ≤ r^2)
    nlinarith
  have hn := (Nat.mul_pos hk hr).trans_le hkr
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hrs : r ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hkr)
  have hrn : r ≤ n := hrs.trans (Nat.div_le_self ..)
  have hB : 0 < threshold n k r := Nat.mul_pos hk (Nat.choose_pos hrs)
  have hρ : ((2*k:ℕ):ℚ)*r^2/n ≤ 1/2 := by
    rw [div_le_iff₀ hnq]
    have hh : (4:ℚ)*k*r^2 ≤ n := by exact_mod_cast hsize
    push_cast
    linarith
  apply (certificate_bound hn hr hrn hB hupper hρ).trans
  have hchoose := binomial_ratio hk hr (by nlinarith : 2*k*r^2 ≤ n)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hcomb : 2*(t+1).choose 2 = (t+1)*t := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (t+1) 1
  have hpower : (4:ℚ)^t*(k:ℚ)^(2*t) ≤ (2:ℚ)^(2*(t+1).choose 2) := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 4*(k:ℚ)^2)
      (by exact_mod_cast hlower : (4:ℚ)*(k:ℚ)^2 ≤ 2^(t+1)) t
    simpa [mul_pow, ← pow_mul, hcomb] using hh
  have hBq : (0:ℚ) < threshold n k (t+1) := by exact_mod_cast hB
  simp only [Nat.succ_sub_one, div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 2*(2*(k:ℚ)^(t+1)*((n/k).choose (t+1) : ℚ))^2*4^t := by
      gcongr
    _ = 8 * ((4:ℚ)^t*(k:ℚ)^(2*t)) * (threshold n k (t+1) : ℚ)^2 := by
      simp only [threshold, Nat.cast_mul, pow_succ, mul_comm 2 t, pow_mul]
      ring
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower (by norm_num : (0:ℚ) ≤ 8))
        (sq_nonneg (threshold n k (t+1) : ℚ))

/-- Exact integer form of the radius `ceil(log₂(4 k²))`. -/
def radius (k : ℕ) := Nat.clog 2 (4*k^2)

theorem radius_bounds {k : ℕ} (hk : 0 < k) :
    0 < radius k ∧ 4*k^2 ≤ 2^(radius k) ∧ 2^(radius k-1) ≤ (2*k)^2 := by
  have h : 1 < 4*k^2 := by nlinarith [Nat.one_le_pow 2 k hk]
  refine ⟨Nat.clog_pos (by decide) h, Nat.le_pow_clog (by decide) _, ?_⟩
  have hh := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h).le
  simpa [radius, Nat.pred_eq_sub_one, mul_pow] using hh

open Filter Topology

/-- Strong separation in the finite-size regime once the number of colors
diverges. The expectation is under the uniform graph distribution. -/
theorem separates_of_size (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hsize : ∀ᶠ n in atTop, 4*k n*(radius (k n))^2 ≤ n) :
    (∀ᶠ n in atTop, ∀ G : EdgeSet n, (graph G).Colorable (k n) →
      1 ≤ MvPolynomial.eval (edgeValue G) (certificate n (k n) (radius (k n)))) ∧
    Tendsto (fun n => (nullMean n (fun G =>
      (MvPolynomial.eval (edgeValue G) (certificate n (k n) (radius (k n))))^2) : ℝ))
      atTop (𝓝 0) := by
  have hkpos := hk.eventually_ge_atTop 1
  constructor
  · filter_upwards [hkpos, hsize] with n hkn hs
    obtain ⟨hr, _, _⟩ := radius_bounds hkn
    have hkr : k n * radius (k n) ≤ n := by
      have h := Nat.mul_le_mul_left (k n)
        (Nat.le_pow (by decide : 0 < 2) : radius (k n) ≤ (radius (k n))^2)
      nlinarith
    have hrs : radius (k n) ≤ n / k n := (Nat.le_div_iff_mul_le hkn).mpr (by simpa [Nat.mul_comm] using hkr)
    exact (normalized_certificate n (k n) _ hr (Nat.mul_pos hkn (Nat.choose_pos hrs))).2.1
  · have ht : Tendsto (fun n => radius (k n)-1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [hk.eventually_ge_atTop (2^(b+1)+1)] with n hn
      have hh : 2^(b+1) < 4*(k n)^2 := by
        have hpow := (Nat.le_pow (by decide : 0 < 2) : k n ≤ (k n)^2)
        omega
      have hrad : b+1 < radius (k n) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hh
      omega
    refine squeeze_zero' (g := fun n => 8*(1/4:ℝ)^(radius (k n)-1)) ?_ ?_ ?_
    · apply Eventually.of_forall
      intro n
      exact_mod_cast (show 0 ≤ nullMean n (fun G =>
        (MvPolynomial.eval (edgeValue G) (certificate n (k n) (radius (k n))))^2) by
          exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    · filter_upwards [hkpos, hsize] with n hkn hs
      obtain ⟨hr,hl,hu⟩ := radius_bounds hkn
      have hh := (Rat.cast_le (K := ℝ)).mpr (exponential_certificate_bound hkn hr hs hl hu)
      push_cast at hh
      exact hh
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).comp ht).const_mul 8

noncomputable def logConstant : ℝ := 4 / Real.log 2 + 1

theorem radius_le_log {k n : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hlog : 1 ≤ Real.log n) : (radius k : ℝ) ≤ logConstant * Real.log n := by
  have h4 : 4*k^2 ≤ n^4 := by
    calc
      _ ≤ 4*n^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkn _)
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  calc
    _ ≤ (Nat.clog 2 (n^4):ℝ) := by exact_mod_cast Nat.clog_mono_right 2 h4
    _ ≤ Real.logb 2 ((n:ℝ)^4)+1 := by
      rw [← Real.natCeil_logb_natCast]
      push_cast
      exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by
        have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact one_le_pow₀ this))).le
    _ = (4/Real.log 2)*Real.log n+1 := by rw [Real.logb_pow, Real.logb]; norm_num; ring
    _ ≤ _ := by unfold logConstant; linarith

/-- For each sufficiently large vertex count, the overlap estimate applies
to every color count in the polynomial regime simultaneously. -/
theorem eventually_radius_factor {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (n:ℝ)^(1-γ) →
      M*(k:ℝ)*(radius k:ℝ)^2 ≤ n := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC : 0 < logConstant := by
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold logConstant; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, M*logConstant^2*(Real.log n)^2 ≤ (n:ℝ)^γ := by
    have hh := (isLittleO_log_rpow_rpow_atTop 2 hγ).bound
      (c := 1/(M*logConstant^2)) (by positivity)
    filter_upwards [hnat.eventually hh] with n hn
    change ‖(Real.log (n:ℝ))^(2:ℝ)‖ ≤ 1/(M*logConstant^2)*‖(n:ℝ)^γ‖ at hn
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_div_mul_eq_div] at hn
    have hx := (le_div_iff₀ (by positivity : 0 < M*logConstant^2)).mp hn
    simpa [mul_comm] using hx
  filter_upwards [eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1,
    hsmall] with n hn hlog hs
  intro k hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  have hkn : k ≤ n := by
    have hh := Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1-γ ≤ 1)
    exact_mod_cast hu.trans (by simpa using hh : (n:ℝ)^(1-γ) ≤ n)
  have hrad := radius_le_log hn hkn hlog
  have h4 : M*(radius k:ℝ)^2 ≤ (n:ℝ)^γ := by
    apply le_trans _ hs
    have hh := pow_le_pow_left₀ (by positivity) hrad 2
    calc
      _ ≤ M*(logConstant * Real.log n)^2 := mul_le_mul_of_nonneg_left hh hM.le
      _ = _ := by ring
  have hfinal : M*k*(radius k:ℝ)^2 ≤ n := by
    calc
      _ = (k:ℝ)*(M*(radius k:ℝ)^2) := by ring
      _ ≤ (n:ℝ)^(1-γ)*(n:ℝ)^γ := mul_le_mul hu h4 (by positivity) (by positivity)
      _ = n := by rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
  exact hfinal

theorem eventually_radius_size {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (n:ℝ)^(1-γ) → 4*k*(radius k)^2 ≤ n := by
  filter_upwards [eventually_radius_factor hγ (show (0:ℝ)<4 by norm_num)] with n h
  intro k hk
  exact_mod_cast h k hk

/-- Polynomial color range in the paper. For every sequence of admissible
numbers of colors, the normalized edge polynomial stays at least one on
all colorable graphs and has null second moment tending to zero. -/
theorem strong_separation (k : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hreg : ∀ᶠ n : ℕ in atTop, (n:ℝ)^γ ≤ k n ∧ (k n:ℝ) ≤ (n:ℝ)^(1-γ)) :
    (∀ᶠ n in atTop, ∀ G : EdgeSet n, (graph G).Colorable (k n) →
      1 ≤ MvPolynomial.eval (edgeValue G) (certificate n (k n) (radius (k n)))) ∧
    Tendsto (fun n => (nullMean n (fun G =>
      (MvPolynomial.eval (edgeValue G) (certificate n (k n) (radius (k n))))^2) : ℝ))
      atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hreg, ((tendsto_rpow_atTop hγ).comp hnat).eventually_ge_atTop (b:ℝ)]
      with n h hb
    exact_mod_cast hb.trans h.1
  apply separates_of_size k hk
  filter_upwards [hreg, eventually_radius_size hγ] with n hn hs
  exact hs (k n) hn.2

/-- An explicit logarithmic-square degree bound for the separating
polynomial. The constant is independent of the color count. -/
theorem certificate_degree_log {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (hlog : 1 ≤ Real.log n) :
    ((certificate n k (radius k)).totalDegree : ℝ) ≤
      ((4/Real.log 2+1)*Real.log n)^2 := by
  have hdeg : (certificate n k (radius k)).totalDegree ≤ (radius k).choose 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using degree_countPolynomial n (radius k))
  calc
    _ ≤ ((radius k:ℝ)^2) := by exact_mod_cast hdeg.trans (Nat.choose_le_pow _ _)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (radius_le_log hn hk hlog) _

/-- Exact number of edge factors in a direct evaluation of the displayed
sum of products. -/
theorem direct_factor_count (n r : ℕ) :
    (∑ S ∈ sizeSets n r, (pairs S).card) = n.choose r * r.choose 2 ∧
    n.choose r * r.choose 2 ≤ n^(r+2) := by
  constructor
  · calc
      _ = ∑ _S ∈ sizeSets n r, r.choose 2 := by
        apply sum_congr rfl
        intro S hS
        simp [pairs, card_powersetCard, (mem_powersetCard.mp hS).2]
      _ = _ := by simp [sizeSets, card_powersetCard]
  · rcases le_or_gt r n with hr | hr
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.choose_le_pow _ _)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hr 2))
    · simp [Nat.choose_eq_zero_of_lt hr]

end PlantedColoring.IndependentSets
