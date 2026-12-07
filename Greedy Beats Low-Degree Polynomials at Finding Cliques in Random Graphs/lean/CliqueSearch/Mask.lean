import CliqueSearch.Conditional
import CliqueSearch.Model

/-! Random vertex restrictions retain an edge away from a vertex with probability θ³. -/
namespace CliqueSearch
noncomputable section
open scoped BigOperators
open BiasedCube

private theorem mean_fintype_sum {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    (p : ℝ) (v : V → (E → Bool) → ℝ) :
    mean p (fun x => ∑ i, v i x) = ∑ i, mean p (v i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Probability that specified vertices all survive the independent restriction. -/
theorem mask_all {V : Type*} [Fintype V] [DecidableEq V] (θ : ℝ)
    (T : Finset V) (c : ℝ) :
    mean θ (fun m => if (∀ i ∈ T, m i = true) then c else 0) = θ^T.card*c := by
  classical
  let a (i : V) (b : Bool) : ℝ := if i ∈ T then bit b else 1
  have hind (m : V → Bool) : (if (∀ i ∈ T, m i = true) then c else 0) =
      (∏ i, a i (m i)) * c := by
    by_cases hh : ∀ i ∈ T, m i = true
    · have ha (i : V) : a i (m i) = 1 := by
        by_cases hi : i ∈ T
        · simp [a, hi, hh i hi, bit]
        · simp [a, hi]
      rw [if_pos hh]
      simp [ha]
    · obtain ⟨i, hi, hb⟩ : ∃ i ∈ T, m i = false := by simpa using hh
      rw [if_neg hh, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hi, hb, bit]), zero_mul]
  have hprod : (∑ m : V → Bool, atom θ m * ∏ i, a i (m i)) =
      ∏ i, (∑ b : Bool, weight θ b * a i b) := by
    rw [Fintype.prod_sum]
    simp [atom, Finset.prod_mul_distrib]
  have hbit (i : V) : (∑ b : Bool, weight θ b * a i b) = if i ∈ T then θ else 1 := by
    by_cases hi : i ∈ T <;> simp [weight, a, hi, bit]
  simp_rw [mean, hind, ← mul_assoc, ← Finset.sum_mul, hprod, hbit]
  simp

/-- The unrevealed coordinates after fixing the exterior of the induced
graph and the row at i. For an omitted vertex this set is empty. -/
def activeEdges {n : ℕ} (i : Fin n) (m : Fin n → Bool) : Finset (Edge n) :=
  Finset.univ.filter fun e => i ∉ e.1.toFinset ∧ ∀ v ∈ insert i e.1.toFinset, m v = true

theorem mask_charge {n : ℕ} (θ : ℝ) (c : Fin n → Edge n → ℝ) :
    mean θ (fun m => ∑ i, ∑ e ∈ activeEdges i m, c i e) =
      θ^3 * ∑ i, ∑ e ∈ Finset.univ.filter (fun e : Edge n => i ∉ e.1.toFinset), c i e := by
  classical
  simp only [activeEdges, Finset.sum_filter]
  rw [mean_fintype_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mean_fintype_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  by_cases hi : i ∈ e.1.toFinset
  · simp [hi, mean]
  · simp only [hi, not_false_eq_true, true_and, ↓reduceIte]
    convert mask_all θ (insert i e.1.toFinset) (c i e) using 1
    · congr 1
      funext m
      by_cases h : ∀ v ∈ insert i e.1.toFinset, m v = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · rw [Finset.card_insert_of_notMem hi, Sym2.card_toFinset_of_not_isDiag _ e.2]

/-- The averaged conditional variance in the proof of the cubic theorem. -/
theorem mask_variance {n : ℕ} {p θ : ℝ} (hp : 0 < p) (h1 : p < 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (f : Fin n → (Edge n → Bool) → ℝ) :
    mean θ (fun m => ∑ i, mean p (fun x =>
      (f i x - revealed p (Finset.univ \ activeEdges i m) (f i) x)^2)) ≤
      θ^3 * ∑ i, ∑ e ∈ Finset.univ.filter (fun e : Edge n => i ∉ e.1.toFinset),
        edgeInfluence p e (f i) := by
  rw [← mask_charge θ (fun i e => edgeInfluence p e (f i))]
  apply Finset.sum_le_sum; intro m _
  have ha : 0 ≤ atom θ m := by
    apply Finset.prod_nonneg; intro i _; cases h : m i <;> simp [weight, ht, ht']
  apply mul_le_mul_of_nonneg_left _ ha
  apply Finset.sum_le_sum; intro i _
  simpa using residual_variance_le hp h1 (Finset.univ \ activeEdges i m) (f i)

/-- The loss in passing from a score threshold to a lower row-mean threshold
is bounded by the squared difference. -/
theorem threshold_loss {a b g h : ℝ} (hab : a < b) :
    (if b ≤ g then (1:ℝ) else 0) ≤ (if a ≤ h then 1 else 0) + (g-h)^2/(b-a)^2 := by
  have hd : 0 < (b-a)^2 := by positivity
  split_ifs with h₁ h₂
  · linarith [div_nonneg (sq_nonneg (g-h)) hd.le]
  · simp only [zero_add]
    rw [le_div_iff₀ hd, one_mul]
    have hm := mul_self_le_mul_self (sub_nonneg.mpr hab.le) (by linarith : b-a ≤ g-h)
    nlinarith
  · positivity
  · positivity

end
end CliqueSearch
