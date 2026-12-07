import CliqueSearch.Influence
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities

/-! Summing the missing-edge energy estimates over disjoint rarity ranges. -/
namespace CliqueSearch
noncomputable section
open scoped BigOperators

private theorem exp_loss {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) :
    L*(1+8*L*γ)*Real.exp (-L) ≤ 1+32*γ := by
  have h₁ : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h' : L/2 ≤ Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
  have h₂ := mul_self_le_mul_self (by linarith : 0 ≤ L/2) h'
  rw [← Real.exp_add, add_halves] at h₂
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]
  nlinarith [mul_le_mul_of_nonneg_right h₂ hγ]

/-- One rarity range. The charge J(i,j) is directed, so each direction is
counted exactly once after the good-pair estimate is summed. -/
theorem bucket_cost {V : Type*} [DecidableEq V] (B : Finset V) (u : V → ℝ)
    (bad : V → V → Prop) [DecidableRel bad] (J : V → V → ℝ)
    {L γ C : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hu : ∀ i ∈ B, 0 ≤ u i) (hw : ∀ i ∈ B, u i ≤ Real.exp (-L))
    (hr : ∀ i ∈ B, ((B.filter (bad i)).card : ℝ) ≤ 4*L*γ)
    (hJ : ∀ i ∈ B, ∀ j ∈ B, 0 ≤ J i j)
    (hp : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬bad i j → ¬bad j i →
      L * u i * u j ≤ C*(J i j + J j i)) :
    L * (∑ i ∈ B, u i)^2 ≤
      2*C*(∑ i ∈ B, ∑ j ∈ B, J i j) + (1+32*γ)*(∑ i ∈ B, u i) := by
  let m := ∑ i ∈ B, u i
  have hm : 0 ≤ m := Finset.sum_nonneg hu
  have hsum := good_pair_weight B u bad (4*L*γ) (Real.exp (-L)) hu hw hr
  have hmult := mul_le_mul_of_nonneg_left hsum hL
  have hcomp :
      L*(∑ i ∈ B, ∑ j ∈ B, if i ≠ j ∧ ¬bad i j ∧ ¬bad j i then u i*u j else 0) ≤
        C*(∑ i ∈ B, ∑ j ∈ B, (J i j + J j i)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    split_ifs with hg
    · simpa [mul_assoc] using hp i hi j hj hg.1 hg.2.1 hg.2.2
    · simpa using mul_nonneg hC (add_nonneg (hJ i hi j hj) (hJ j hj i hi))
  have hsym : (∑ i ∈ B, ∑ j ∈ B, (J i j+J j i)) =
      2*(∑ i ∈ B, ∑ j ∈ B, J i j) := by
    simp only [Finset.sum_add_distrib, two_mul]
    congr 1
    rw [Finset.sum_comm]
  rw [hsym] at hcomp
  have he := mul_le_mul_of_nonneg_right (exp_loss hL hγ) hm
  dsimp only [m] at he
  nlinarith only [hmult,hcomp,he]

/-- Dyadic levels covering any finite set of log-probabilities at least t.
The half-open intervals include their lower endpoint and exclude their upper
endpoint; the energy hypothesis only needs their closed bounds. -/
theorem rare_mass_cost {V : Type*} [DecidableEq V] (B : Finset V)
    (z u charge : V → ℝ) {t : ℝ} (ht : 0 < t) (hrare : ∀ i ∈ B, t ≤ z i)
    (hcost : ∀ (k : ℕ) (S : Finset V), S ⊆ B →
      (∀ i ∈ S, 2^k*t ≤ z i ∧ z i ≤ 2*(2^k*t)) →
      2^k*t*(∑ i ∈ S, u i)^2 ≤ ∑ i ∈ S, charge i) :
    t * (∑ i ∈ B, u i)^2 ≤ 2 * (∑ i ∈ B, charge i) := by
  classical
  have hex (i : V) (hi : i ∈ B) : ∃ k : ℕ, 2^k*t ≤ z i ∧ z i < 2*(2^k*t) := by
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div ht).mpr (hrare i hi))
      (by norm_num : (1:ℝ)<2)
    refine ⟨k, (le_div_iff₀ ht).mp hk, ?_⟩
    have h := (div_lt_iff₀ ht).mp hk'
    rw [pow_succ] at h
    linarith
  let g (i : V) : ℕ := if h : i ∈ B then (hex i h).choose else 0
  let S (k : ℕ) := B.filter (fun i => g i = k)
  let N := B.sup g + 1
  have hmap (i : V) (hi : i ∈ B) : g i ∈ Finset.range N := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  have hs (v : V → ℝ) : (∑ k ∈ Finset.range N, ∑ i ∈ S k, v i) = ∑ i ∈ B, v i :=
    Finset.sum_fiberwise_of_maps_to hmap v
  let m (k : ℕ) := ∑ i ∈ S k, u i
  have hbound (k : ℕ) : 2^k*t*(m k)^2 ≤ ∑ i ∈ S k, charge i := by
    apply hcost k (S k) (Finset.filter_subset _ _)
    intro i hi
    obtain ⟨hib, hval⟩ := Finset.mem_filter.mp hi
    have he := (hex i hib).choose_spec
    have hid : (hex i hib).choose = k := by simpa [g,hib] using hval
    rw [hid] at he
    exact ⟨he.1,he.2.le⟩
  have hgeo : (∑ k ∈ Finset.range N, (1/2 : ℝ)^k) ≤ 2 := by
    rw [Finset.range_eq_Ico]
    have h := geom_sum_Ico_le_of_lt_one (m:=0) (n:=N) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ) < 1)
    norm_num at h ⊢
    exact h
  have hCS : (∑ k ∈ Finset.range N, m k)^2 ≤
      (∑ k ∈ Finset.range N, (1/2:ℝ)^k) * (∑ k ∈ Finset.range N, 2^k*(m k)^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intros; positivity
    · intros; positivity
    · intro k _
      rw [← mul_assoc, ← mul_pow]
      norm_num
  have he := mul_le_mul_of_nonneg_right hgeo (show 0 ≤ ∑ k ∈ Finset.range N, 2^k*(m k)^2 from
    Finset.sum_nonneg fun _ _ => by positivity)
  have hsum : t*(∑ k ∈ Finset.range N, 2^k*(m k)^2) ≤ ∑ i ∈ B, charge i := by
    rw [Finset.mul_sum, ← hs charge]
    apply Finset.sum_le_sum; intro k _
    simpa [mul_left_comm, mul_comm, mul_assoc] using hbound k
  have hfinal := mul_le_mul_of_nonneg_left (hCS.trans he) ht.le
  change t*(∑ k ∈ Finset.range N, ∑ i ∈ S k, u i)^2 ≤ _ at hfinal
  rw [hs] at hfinal
  nlinarith only [hfinal,hsum]

/-- If three quarters of the mass has log-probability at least ηM, those
buckets supply the cubic power with explicit factor 9/32. -/
theorem cubic_of_rare_mass {V : Type*} [DecidableEq V] (B : Finset V) (z u charge : V → ℝ)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hmass : 3*M/4 ≤ ∑ i ∈ B, u i) (hrare : ∀ i ∈ B, η*M ≤ z i)
    (hcost : ∀ (k : ℕ) (S : Finset V), S ⊆ B →
      (∀ i ∈ S, 2^k*(η*M) ≤ z i ∧ z i ≤ 2*(2^k*(η*M))) →
      2^k*(η*M)*(∑ i ∈ S, u i)^2 ≤ ∑ i ∈ S, charge i) :
    (9/32:ℝ)*η*M^3 ≤ ∑ i ∈ B, charge i := by
  have h := rare_mass_cost B z u charge (mul_pos hη hM) hrare hcost
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ 3*M/4) hmass
  have ht := mul_le_mul_of_nonneg_left hs (mul_pos hη hM).le
  nlinarith only [h,ht]

end
end CliqueSearch
