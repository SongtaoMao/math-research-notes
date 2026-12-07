import CliqueSearch.DegreeZero
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-! The overlap calculation for the cliques in one block of Section 3. -/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace CliqueSearch

/-- The edge indicators that must all equal one for a vertex set to be a clique. -/
def cliquePairs {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  S.sym2.filter (fun e => ¬e.IsDiag)

@[simp] theorem card_cliquePairs {n : ℕ} (S : Finset (Fin n)) :
    (cliquePairs S).card = S.card.choose 2 := by
  rw [cliquePairs, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]

theorem cliquePairs_nondiag {n : ℕ} {S : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ cliquePairs S) : ¬e.IsDiag := (Finset.mem_filter.mp h).2

@[simp] theorem mk_mem_cliquePairs {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    Sym2.mk i j ∈ cliquePairs S ↔ (i ∈ S ∧ j ∈ S) ∧ i ≠ j := by
  simp only [cliquePairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]

theorem contains_cliquePairs {n : ℕ} (S : Finset (Fin n)) :
    containsEdges (cliquePairs S) = {G : Graph n | G.IsClique (S : Set (Fin n))} := by
  ext G
  constructor
  · intro h i hi j hj hij
    exact h _ ((mk_mem_cliquePairs _ _ _).2 ⟨⟨hi, hj⟩, hij⟩)
  · intro h e
    induction e using Sym2.ind with
    | _ i j =>
      intro he
      obtain ⟨⟨hi,hj⟩, hij⟩ := (mk_mem_cliquePairs _ _ _).1 he
      exact h hi hj hij

theorem prob_fixed_clique {n : ℕ} (p : unitInterval) (S : Finset (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) p {G : Graph n | G.IsClique (S : Set (Fin n))} =
      (unitInterval.toNNReal p : ℝ≥0∞)^(S.card.choose 2) := by
  rw [← contains_cliquePairs, prob_containsEdges p _ (fun _ he => cliquePairs_nondiag he),
    card_cliquePairs]

theorem cliquePairs_inter {n : ℕ} (S T : Finset (Fin n)) :
    cliquePairs S ∩ cliquePairs T = cliquePairs (S ∩ T) := by
  ext e
  induction e using Sym2.ind with
  | _ i j => simp only [Finset.mem_inter, mk_mem_cliquePairs]; tauto

theorem containsEdges_union {n : ℕ} (F T : Finset (Sym2 (Fin n))) :
    containsEdges (F ∪ T) = containsEdges F ∩ containsEdges T := by
  ext G
  simp [containsEdges, or_imp, forall_and]

/-- At least choose(|S|,2) − choose(|S ∩ A|,2) new edges are required. -/
theorem forced_union_card {n : ℕ} (A S : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) (hF : F ⊆ cliquePairs A) :
    F.card + (S.card.choose 2 - (S ∩ A).card.choose 2) ≤ (F ∪ cliquePairs S).card := by
  have sub : F ∩ cliquePairs S ⊆ cliquePairs S ∩ cliquePairs A :=
    fun e he => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2, hF (Finset.mem_inter.mp he).1⟩
  have hc := Finset.card_le_card sub
  rw [cliquePairs_inter, card_cliquePairs] at hc
  have hu := Finset.card_union_add_card_inter F (cliquePairs S)
  rw [card_cliquePairs] at hu
  have hle := Finset.card_le_card (Finset.subset_union_left (s₂ := cliquePairs S) (s₁ := F))
  omega

/-- Joint probability version of the conditional estimate, valid even for p = 0.
    Previously exposed successful candidates have all their known edges inside A.
    At most choose(|S ∩ A|,2) of the new candidate's edges were already exposed. -/
theorem prob_clique_after_forced_edges {n : ℕ} (p : unitInterval) (A S : Finset (Fin n))
    (F : Finset (Sym2 (Fin n))) (hF : F ⊆ cliquePairs A) :
    SimpleGraph.binomialRandom (Fin n) p
        (containsEdges F ∩ {G : Graph n | G.IsClique (S : Set (Fin n))}) ≤
      SimpleGraph.binomialRandom (Fin n) p (containsEdges F) *
        (unitInterval.toNNReal p : ℝ≥0∞)^(S.card.choose 2 - (S ∩ A).card.choose 2) := by
  rw [← contains_cliquePairs, ← containsEdges_union]
  have hF' := fun e (he : e ∈ F) => cliquePairs_nondiag (hF he)
  rw [prob_containsEdges p _ (fun e he => (Finset.mem_union.mp he).elim (hF' e) cliquePairs_nondiag),
      prob_containsEdges p F hF', ← pow_add]
  have hp : (unitInterval.toNNReal p : ℝ≥0∞) ≤ 1 := by exact_mod_cast p.property.2
  apply pow_le_pow_of_le_one (by exact bot_le) hp
  exact forced_union_card A S F hF

/-- Count large intersections by choosing a witness of size t in A. -/
theorem count_candidates_overlap {n s t : ℕ} (V A : Finset (Fin n)) (hAV : A ⊆ V) (ht : t ≤ s) :
    ((V.powersetCard s).filter (fun S => t ≤ (S ∩ A).card)).card ≤
      A.card.choose t * (V.card - t).choose (s - t) := by
  classical
  let family := fun T : Finset (Fin n) => (V.powersetCard s).filter (T ⊆ ·)
  have hsub : (V.powersetCard s).filter (fun S => t ≤ (S ∩ A).card) ⊆
      (A.powersetCard t).biUnion family := by
    intro S hS
    obtain ⟨hSV, hk⟩ := Finset.mem_filter.mp hS
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hk
    exact Finset.mem_biUnion.mpr ⟨T,
      Finset.mem_powersetCard.mpr ⟨hT.trans Finset.inter_subset_right, hcard⟩,
      Finset.mem_filter.mpr ⟨hSV, hT.trans Finset.inter_subset_left⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ A.powersetCard t, (family T).card := Finset.card_biUnion_le
    _ = ∑ _T ∈ A.powersetCard t, (V.card - t).choose (s - t) := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨hTA, htc⟩ := Finset.mem_powersetCard.mp hT
      simpa [family, htc] using
        Finset.card_filter_powersetCard_subset T V s (hTA.trans hAV) (htc ▸ ht)
    _ = _ := by simp

/-- Sampling t vertices without replacement from an s-set inside m vertices
    gives a probability at most (s/m)^t. Clearing denominators includes t=0. -/
theorem choose_ratio_pow (s m t : ℕ) (hsm : s ≤ m) (hts : t ≤ s) :
    s.choose t * m^t ≤ m.choose t * s^t := by
  have falling : s.descFactorial t * m^t ≤ m.descFactorial t * s^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht : t ≤ s := by omega
      have key : (s-t) * m ≤ (m-t) * s := by
        rw [Nat.sub_mul, Nat.sub_mul, mul_comm m s]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t hsm) _
      simp only [Nat.descFactorial_succ, pow_succ]
      calc
        _ = ((s-t)*m) * (s.descFactorial t * m^t) := by ring
        _ ≤ ((m-t)*s) * (m.descFactorial t * s^t) := Nat.mul_le_mul key (ih ht)
        _ = _ := by ring
  simpa [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, Nat.factorial_pos] using falling

/-- The fraction of s-sets meeting A in at least t vertices is at most
    choose(|A|,t) (s/|V|)^t. The inequality is stated without divisions. -/
theorem uniform_overlap_tail {n s t : ℕ} (V A : Finset (Fin n)) (hAV : A ⊆ V)
    (hs : s ≤ V.card) (ht : t ≤ s) :
    ((V.powersetCard s).filter (fun S => t ≤ (S ∩ A).card)).card * V.card ^ t ≤
      (V.powersetCard s).card * (A.card.choose t * s^t) := by
  let m := V.card
  have key : (m-t).choose (s-t) * m^t ≤ m.choose s * s^t := by
    have hpos : 0 < m.choose t := Nat.choose_pos (ht.trans hs)
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (m.choose t * (m-t).choose (s-t)) * m^t := by ring
      _ = (m.choose s * s.choose t) * m^t := by rw [← Nat.choose_mul ht]
      _ ≤ m.choose s * (m.choose t * s^t) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_ratio_pow s m t hs ht)
      _ = _ := by ring
  rw [Finset.card_powersetCard]
  calc
    _ ≤ (A.card.choose t * (m-t).choose (s-t)) * m^t :=
      Nat.mul_le_mul_right _ (count_candidates_overlap V A hAV ht)
    _ ≤ A.card.choose t * (m.choose s * s^t) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ key
    _ = _ := by dsimp [m]; ring

/-- Summing the overlap penalty costs a factor of at most two whenever
    |A| s q / |V| ≤ 1/2. -/
theorem sum_overlap_powers {n s : ℕ} (V A : Finset (Fin n)) (hAV : A ⊆ V)
    (hs : s ≤ V.card) (hm : 0 < V.card) (q : ℝ) (hq : 0 ≤ q)
    (hsmall : (A.card : ℝ)*s*q ≤ (V.card : ℝ)/2) :
    ∑ S ∈ V.powersetCard s, q^(S∩A).card ≤ 2*(V.card.choose s : ℝ) := by
  classical
  let U := V.powersetCard s
  let f := fun S : Finset (Fin n) => (S∩A).card
  let N := (V.card.choose s : ℝ)
  have hf S (hS : S ∈ U) : f S ∈ Finset.range (s+1) := by
    apply Finset.mem_range.mpr
    have hc := Finset.card_le_card (Finset.inter_subset_left (s₂ := A) (s₁ := S))
    have hsS := (Finset.mem_powersetCard.mp hS).2
    dsimp [f]; omega
  have slice (t : ℕ) (ht : t ≤ s) :
      ∑ S ∈ U.filter (fun S => f S = t), q^(f S) ≤ N*(1/2:ℝ)^t := by
    let L := U.filter (fun S => f S = t)
    have hsum : ∑ S ∈ L, q^(f S) = (L.card : ℝ)*q^t := by
      calc
        _ = ∑ _S ∈ L, q^t := Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
        _ = _ := by simp
    rw [hsum]
    have hsub : L ⊆ U.filter (fun S => t ≤ f S) :=
      fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
        le_of_eq (Finset.mem_filter.mp hS).2.symm⟩
    have raw := (Nat.mul_le_mul_right (V.card^t) (Finset.card_le_card hsub)).trans
      (uniform_overlap_tail V A hAV hs ht)
    rw [Finset.card_powersetCard] at raw
    have hraw : (L.card : ℝ)*(V.card : ℝ)^t ≤ N*((A.card.choose t : ℝ)*(s : ℝ)^t) := by
      dsimp [N]
      exact_mod_cast raw
    have hchoose : (A.card.choose t : ℝ) ≤ (A.card : ℝ)^t := by exact_mod_cast Nat.choose_le_pow A.card t
    have hm' : 0 < (V.card : ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_right _ (pow_pos hm' t)
    calc
      _ = (L.card*(V.card:ℝ)^t)*q^t := by ring
      _ ≤ (N*((A.card.choose t:ℝ)*(s:ℝ)^t))*q^t :=
        mul_le_mul_of_nonneg_right hraw (pow_nonneg hq _)
      _ ≤ N*(((A.card:ℝ)*s*q)^t) := by
        calc
          _ ≤ (N*((A.card:ℝ)^t*(s:ℝ)^t))*q^t := by dsimp [N]; gcongr
          _ = _ := by simp only [mul_pow]; ring
      _ ≤ N*(((V.card:ℝ)/2)^t) := by
        dsimp [N]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)
      _ = _ := by rw [show (V.card:ℝ)/2 = (1/2:ℝ)*V.card by ring, mul_pow]; ring
  have hgeom : ∑ t ∈ Finset.range (s+1), (1/2:ℝ)^t ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    have hpow : 0 ≤ (1/2:ℝ)^(s+1) := by positivity
    apply (div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)).mpr
    linarith
  change ∑ S ∈ U, q^(f S) ≤ 2*N
  calc
    _ = ∑ t ∈ Finset.range (s+1), ∑ S ∈ U.filter (fun S => f S = t), q^(f S) :=
      (Finset.sum_fiberwise_of_maps_to hf _).symm
    _ ≤ ∑ t ∈ Finset.range (s+1), N*(1/2:ℝ)^t :=
      Finset.sum_le_sum (fun t ht => slice t (by simpa using Finset.mem_range.mp ht))
    _ ≤ 2*N := by rw [← Finset.mul_sum, mul_comm 2 N]; exact mul_le_mul_of_nonneg_left hgeom (by dsimp [N]; positivity)

/-- If q compensates for the average edge cost of an s-clique, q^t
    compensates for the edges shared by any intersection of size t. -/
theorem overlap_penalty {s t : ℕ} (hs : 0 < s) (ht : t ≤ s) (p q : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hbudget : 1 ≤ p^(s.choose 2)*q^s) :
    p^(s.choose 2-t.choose 2) ≤ p^(s.choose 2)*q^t := by
  have scale : t.choose 2*s ≤ s.choose 2*t := by
    have h1 : t.choose 2*2=t*(t-1) := by simpa using Nat.choose_succ_right_eq t 1
    have h2 : s.choose 2*2=s*(s-1) := by simpa using Nat.choose_succ_right_eq s 1
    have ha : t.choose 2*s*2 = (s*t)*(t-1) := by rw [mul_right_comm _ s 2, h1]; ring
    have hb : s.choose 2*t*2 = (s*t)*(s-1) := by rw [mul_right_comm _ t 2, h2]; ring
    have := Nat.mul_le_mul_left (s*t) (Nat.sub_le_sub_right ht 1)
    omega
  have hpos : 1 ≤ p^(t.choose 2)*q^t := by
    apply (one_le_pow_iff_of_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)) hs.ne').mp
    calc
      1 ≤ (p^(s.choose 2)*q^s)^t := one_le_pow₀ hbudget
      _ ≤ (p^(t.choose 2)*q^t)^s := by
        simp only [mul_pow, ← pow_mul]
        rw [mul_comm t s]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' scale) (pow_nonneg hq _)
  calc
    _ = p^(s.choose 2-t.choose 2)*1 := by simp
    _ ≤ p^(s.choose 2-t.choose 2)*(p^(t.choose 2)*q^t) :=
      mul_le_mul_of_nonneg_left hpos (pow_nonneg hp _)
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.choose_le_choose 2 ht)]

end CliqueSearch
