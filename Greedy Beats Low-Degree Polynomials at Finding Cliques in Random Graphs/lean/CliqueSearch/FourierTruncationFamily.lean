import CliqueSearch.FourierTruncationPool

namespace CliqueSearch.FourierTruncation
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- The joint success probability of two candidates. -/
def jointClique {n : ℕ} (p : unitInterval) (A S : Finset (Fin n)) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) p).real
    (containsEdges (cliquePairs A) ∩ containsEdges (cliquePairs S))

theorem jointClique_symm {n : ℕ} (p : unitInterval) (A S : Finset (Fin n)) :
    jointClique p A S = jointClique p S A := by rw [jointClique,Set.inter_comm]; rfl

theorem jointClique_le {n s : ℕ} (p : unitInterval) (A S : Finset (Fin n))
    (hA : A.card = s) (hS : S.card = s) (hs : 0 < s) (q : ℝ) (hq : 0 ≤ q)
    (hb : 1 ≤ (p:ℝ)^(s.choose 2)*q^s) :
    jointClique p A S ≤ ((p:ℝ)^(s.choose 2))^2 * q^((S ∩ A).card) := by
  classical
  rw [jointClique,← containsEdges_union,measureReal_def,prob_containsEdges p _
    (fun e he => (Finset.mem_union.mp he).elim cliquePairs_nondiag cliquePairs_nondiag)]
  simp only [ENNReal.toReal_pow,ENNReal.coe_toReal,unitInterval.coe_toNNReal]
  have hc := forced_union_card A S (cliquePairs A) (by rfl)
  rw [card_cliquePairs,hA,hS] at hc
  have hd := pow_le_pow_of_le_one p.2.1 p.2.2 hc
  rw [pow_add] at hd
  have hp := overlap_penalty (t := (S ∩ A).card) hs ((Finset.card_le_card Finset.inter_subset_left).trans_eq hS)
    (p:ℝ) q p.2.1 p.2.2 hq hb
  calc
    _ ≤ _ := hd
    _ ≤ (p:ℝ)^(s.choose 2)*(_*_) := mul_le_mul_of_nonneg_left hp (pow_nonneg p.2.1 _)
    _ = _ := by ring

/-- A finite deterministic list for which intersecting distinct successful
indices have small total probability. The parameter Q may be n/(2s²). -/
theorem select_clique_family {n s : ℕ} (p : unitInterval) (V : Finset (Fin n))
    (hs : 0 < s) (hsV : s ≤ V.card) (q Q : ℝ) (hq : 0 ≤ q) (hQ : 0 < Q)
    (hqQ : q ≤ Q) (hbudget : 1 ≤ (p:ℝ)^(s.choose 2)*q^s)
    (hsmall : (s:ℝ)*s*Q ≤ (V.card:ℝ)/2) (M : ℕ) :
    ∃ pick : Fin M → Finset (Fin n), (∀ i, (pick i).card = s) ∧
      (∑ i, ∑ j, if i = j then 0 else if 0 < (pick i ∩ pick j).card then
        jointClique p (pick i) (pick j) else 0) ≤
        (M:ℝ)*(M-1)*(((p:ℝ)^(s.choose 2))^2 * (q/Q) * 2) := by
  classical
  let U := V.powersetCard s
  have hU : U.Nonempty := Finset.powersetCard_nonempty.mpr hsV
  let : Nonempty U := hU.to_subtype
  let cost (a b : U) := if 0 < (a.val ∩ b.val).card then jointClique p a.val b.val else 0
  let K := ((p:ℝ)^(s.choose 2))^2
  have hsym (a b : U) : cost a b = cost b a := by simp only [cost,Finset.inter_comm a.val b.val,jointClique_symm p a.val b.val]
  have hrow (a : U) : ∑ b, cost a b ≤ Fintype.card U * (K * (q/Q) * 2) := by
    have hA := Finset.mem_powersetCard.mp a.property
    have hor := intersecting_overlap_sum V a.val hA.1 hsV (hs.trans_le hsV) q Q hq hQ hqQ
      (by simpa only [hA.2] using hsmall)
    have hco (b : U) : cost a b ≤ K * (if 0 < (b.val ∩ a.val).card then q^((b.val ∩ a.val).card) else 0) := by
      dsimp only [cost]
      rw [Finset.inter_comm a.val b.val]
      split_ifs
      · exact jointClique_le p a.val b.val hA.2 (Finset.mem_powersetCard.mp b.property).2 hs q hq hbudget
      · simp
    calc
      _ ≤ _ := Finset.sum_le_sum fun b _ => hco b
      _ = K * ∑ b ∈ U, (if 0 < (b ∩ a.val).card then q^(b ∩ a.val).card else 0) := by
        rw [← Finset.mul_sum]
        exact congrArg (K * ·) (Finset.sum_coe_sort U (fun b => if 0 < (b ∩ a.val).card then q^(b ∩ a.val).card else 0))
      _ ≤ K * ((q/Q) * (2*(V.card.choose s : ℝ))) := mul_le_mul_of_nonneg_left hor (sq_nonneg _)
      _ = _ := by rw [Fintype.card_coe,show U.card = V.card.choose s from Finset.card_powersetCard s V]; ring
  obtain ⟨f,hf⟩ := choose_pool cost (K * (q/Q) * 2) hsym hrow M
  exact ⟨fun i => (f i).val, fun i => (Finset.mem_powersetCard.mp (f i).property).2,hf⟩

end
end CliqueSearch.FourierTruncation
