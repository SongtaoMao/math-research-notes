import CliqueSearch.Overlap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Selecting a deterministic test family for fixed-probability clique search. -/
namespace CliqueSearch.FourierTruncation
open scoped BigOperators
noncomputable section

/-- Unlike the bound including disjoint pairs, the contribution from nonempty
intersections tends to zero when q/Q tends to zero. -/
theorem intersecting_overlap_sum {n s : ℕ} (V A : Finset (Fin n))
    (hAV : A ⊆ V) (hs : s ≤ V.card) (hm : 0 < V.card) (q Q : ℝ)
    (hq : 0 ≤ q) (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hsmall : (A.card : ℝ)*s*Q ≤ (V.card : ℝ)/2) :
    ∑ S ∈ V.powersetCard s, (if 0 < (S ∩ A).card then q^(S ∩ A).card else 0) ≤
      (q/Q) * (2*(V.card.choose s : ℝ)) := by
  have hratio := div_nonneg hq hQ.le
  calc
    _ ≤ ∑ S ∈ V.powersetCard s, (q/Q)*Q^(S ∩ A).card := by
      apply Finset.sum_le_sum
      intro S _
      split_ifs with h
      · obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
        rw [hd,pow_succ,pow_succ]
        calc
          _ ≤ Q^d*q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqQ d) hq
          _ = _ := by field_simp
      · positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_overlap_powers V A hAV hs hm Q hQ.le hsmall) hratio

/-- Some deterministic list of M candidates has total off-diagonal overlap
cost at most M(M−1) times the worst row average. Repetitions are allowed and
charged in the cost just like any other intersecting pair. -/
theorem choose_pool {C : Type*} [Fintype C] [Nonempty C] (cost : C → C → ℝ) (δ : ℝ)
    (hsymm : ∀ a b, cost a b = cost b a)
    (hrow : ∀ a, ∑ b, cost a b ≤ Fintype.card C * δ) (M : ℕ) :
    ∃ pick : Fin M → C,
      (∑ i, ∑ j, if i = j then 0 else cost (pick i) (pick j)) ≤ (M:ℝ)*(M-1)*δ := by
  classical
  induction M with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ M ih =>
    obtain ⟨f,hf⟩ := ih
    have hav : ∑ a : C, ∑ i : Fin M, cost (f i) a ≤ ∑ _ : C, (M:ℝ)*δ := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin M, Fintype.card C * δ := Finset.sum_le_sum fun i _ => hrow (f i)
        _ = _ := by simp [nsmul_eq_mul]; ring
    obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
    refine ⟨Fin.cons a f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero _),
      Fin.succ_ne_zero,↓reduceIte, zero_add,Fin.succ_inj,Finset.sum_add_distrib]
    have heq : (∑ i, cost a (f i)) = ∑ i, cost (f i) a :=
      Finset.sum_congr rfl fun i _ => hsymm a (f i)
    rw [heq]
    push_cast
    nlinarith only [hf,ha]

end
end CliqueSearch.FourierTruncation
