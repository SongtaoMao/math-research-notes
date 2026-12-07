import CliqueSearch.Overlap
import CliqueSearch.CliqueHull
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The first-moment bound for the clique number on a fixed vertex set. -/
namespace CliqueSearch
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- Largest clique supported inside B. -/
def restrictedCliqueNum {n : ℕ} (G : Graph n) (B : Finset (Fin n)) : ℕ := by
  classical
  exact (B.powerset.filter (fun S : Finset (Fin n) => G.IsClique (S : Set _))).sup Finset.card

theorem clique_card_le_restricted {n : ℕ} {G : Graph n} {S B : Finset (Fin n)}
    (hSB : S ⊆ B) (hS : G.IsClique (S : Set _)) : S.card ≤ restrictedCliqueNum G B := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSB,hS⟩)

theorem hull_restricted_sum {n m : ℕ} {G : Graph n} {g : Point n}
    (hg : g ∈ cappedHull G m) (B : Finset (Fin n)) :
    ∑ i ∈ B, g i ≤ (restrictedCliqueNum G B : ℝ) := by
  classical
  apply (convexHull_min (t := {v : Point n | ∑ i ∈ B, v i ≤ (restrictedCliqueNum G B : ℝ)}) ?_ ?_) hg
  · rintro _ ⟨S, ⟨hS,_⟩,rfl⟩
    change (∑ i ∈ B, if i ∈ S then (1:ℝ) else 0) ≤ _
    have hc : (B ∩ S).card ≤ restrictedCliqueNum G B :=
      clique_card_le_restricted Finset.inter_subset_left (hS.subset (fun _ h => (Finset.mem_inter.mp h).2))
    simpa [Finset.sum_boole] using (show ((B ∩ S).card : ℝ) ≤ (restrictedCliqueNum G B : ℝ) by exact_mod_cast hc)
  · intro x hx y hy a b ha hb hab
    change (∑ i ∈ B, (a*(x i) + b*(y i))) ≤ _
    change (∑ i ∈ B, x i) ≤ _ at hx
    change (∑ i ∈ B, y i) ≤ _ at hy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun z : ℝ => z * restrictedCliqueNum G B) hab]

private def cliqueCount {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (k : ℕ) : ℝ := by
  classical
  exact ∑ S ∈ B.powersetCard k, if G.IsClique (S : Set _) then 1 else 0

private theorem count_bounds_max {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (k : ℕ) :
    (restrictedCliqueNum G B : ℝ) ≤ k+B.card*cliqueCount G B k := by
  classical
  have hn : 0 ≤ cliqueCount G B k := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have hb (S : Finset (Fin n)) (hSB : S ⊆ B) (hS : G.IsClique (S : Set _)) :
      (S.card : ℝ) ≤ k+B.card*cliqueCount G B k := by
    by_cases hs : S.card ≤ k
    · exact le_add_of_le_of_nonneg (by exact_mod_cast hs) (mul_nonneg (by positivity) hn)
    · obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (lt_of_not_ge hs))
      have hTb : T ∈ B.powersetCard k := Finset.mem_powersetCard.mpr ⟨hT.trans hSB,ht⟩
      have hcl : G.IsClique (T : Set _) := hS.subset (fun _ h => hT h)
      have hnum : 1 ≤ cliqueCount G B k := by
        have h := Finset.single_le_sum (f := fun T : Finset (Fin n) =>
          if G.IsClique (T : Set _) then (1:ℝ) else 0)
          (fun _ (_ : _ ∈ B.powersetCard k) => by split <;> norm_num) hTb
        simpa [hcl,cliqueCount] using h
      have hs' : (S.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hSB
      have hm := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ (B.card:ℝ))
      linarith
  have hne : (B.powerset.filter fun S : Finset (Fin n) => G.IsClique (S : Set _)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have he := Finset.mem_filter.mp hS
  rw [show restrictedCliqueNum G B = S.card from hmax]
  exact hb S (Finset.mem_powerset.mp he.1) he.2

local instance (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    have h := SimpleGraph.measurable_edgeSet (MeasurableSet.singleton G.edgeSet)
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using h

private theorem mean_clique_count {n : ℕ} (p : unitInterval) (B : Finset (Fin n)) (k : ℕ) :
    (∫ G, cliqueCount G B k ∂SimpleGraph.binomialRandom (Fin n) p) =
      B.card.choose k * (p:ℝ)^(k.choose 2) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  unfold cliqueCount
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ = ∑ _S ∈ B.powersetCard k, (p:ℝ)^(k.choose 2) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hset : MeasurableSet {G : Graph n | G.IsClique (S : Set _)} := Set.Finite.measurableSet (Set.toFinite _)
      have he := integral_indicator_one (μ:=μ) hset
      rw [measureReal_def, prob_fixed_clique p S, ENNReal.toReal_pow, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal, (Finset.mem_powersetCard.mp hS).2] at he
      simpa [Set.indicator, μ] using he
    _ = _ := by simp

private theorem count_first_moment {n : ℕ} (p : unitInterval) (B : Finset (Fin n)) (k : ℕ) :
    (∫ G, (restrictedCliqueNum G B : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) ≤
      k+(B.card:ℝ)^(k+1)*(p:ℝ)^(k.choose 2) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  calc
    _ ≤ ∫ G, ((k:ℝ)+B.card*cliqueCount G B k) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite (fun G => count_bounds_max G B k)
    _ = k+B.card*(B.card.choose k*(p:ℝ)^(k.choose 2)) := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, integral_const_mul,
        show μ = _ from rfl, mean_clique_count]
      simp
    _ ≤ _ := by
      have hc : (B.card.choose k : ℝ) ≤ (B.card:ℝ)^k := by exact_mod_cast Nat.choose_le_pow B.card k
      have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg p.2.1 (k.choose 2))
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (B.card:ℝ))
      rw [pow_succ]; linarith

/-- The numerical part of the first-moment estimate at a logarithmic cutoff. -/
private theorem clique_tail_le_one {p : ℝ} (hp : 0 < p)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ht : 4*Real.log m ≤ ((k:ℝ)-1)*(-Real.log p)) :
    (m:ℝ)^(k+1)*p^(k.choose 2) ≤ 1 := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlog : (k+1:ℕ)*Real.log m + (k.choose 2:ℝ)*Real.log p ≤ 0 := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hk') hl]
  calc
    _ = Real.exp (((k+1:ℕ):ℝ)*Real.log m + (k.choose 2:ℝ)*Real.log p) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn, Real.exp_log hp]
    _ ≤ 1 := Real.exp_le_one_iff.mpr hlog

/-- Expected maximum clique size for every deterministic vertex subset.
The constant is uniform in its size and in the ambient number of vertices. -/
theorem expected_restrictedCliqueNum {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ) < 1) (B : Finset (Fin n)) :
    (∫ G, (restrictedCliqueNum G B : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) ≤
      (3/Real.log 2 + 4/(-Real.log p)) * Real.log (1+B.card) := by
  classical
  let m := B.card
  by_cases hz : m=0
  · have he : B = ∅ := Finset.card_eq_zero.mp hz
    subst B
    have hem (G : Graph n) : restrictedCliqueNum G ∅ = 0 := by
      unfold restrictedCliqueNum
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro S hS
      have hem := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      simp [hem]
    simp [hem]
  let ℓ := Real.log (1+(m:ℝ))
  let r := -Real.log (p:ℝ)
  have hr : 0 < r := neg_pos.mpr (Real.log_neg hp h1)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hz
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  let k : ℕ := ⌈1+4*ℓ/r⌉₊
  have hk : 1+4*ℓ/r ≤ (k:ℝ) := Nat.le_ceil _
  have ht : 0 ≤ 4*ℓ/r := div_nonneg (mul_nonneg (by norm_num) (h₂.le.trans hl)) hr.le
  have hk₁ : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hcut : 4*Real.log m ≤ ((k:ℝ)-1)*(-Real.log p) := by
    have hl' : Real.log m ≤ ℓ := Real.log_le_log (by positivity)
      (by linarith)
    have hd := (div_le_iff₀ hr).mp (show 4*ℓ/r ≤ (k:ℝ)-1 by linarith)
    linarith
  have htail := clique_tail_le_one hp m k hm hk₁ hcut
  have hceil : (k:ℝ) < (1+4*ℓ/r)+1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : 3 ≤ (3/Real.log 2)*ℓ := by
    have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3/Real.log 2 by positivity)
    field_simp at h ⊢
    linarith
  have he := count_first_moment p B k
  change _ ≤ k+(m:ℝ)^(k+1)*(p:ℝ)^(k.choose 2) at he
  change _ ≤ (3/Real.log 2 + 4/r)*ℓ
  simp only [div_eq_mul_inv] at hceil h3 ⊢
  linarith only [he,htail,hceil,h3]

end
end CliqueSearch
