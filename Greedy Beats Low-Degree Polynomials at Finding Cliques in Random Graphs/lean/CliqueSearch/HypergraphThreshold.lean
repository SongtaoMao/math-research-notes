import CliqueSearch.HypergraphThresholdUpper
import CliqueSearch.HypergraphThresholdRounding
import CliqueSearch.HypergraphThresholdGroups

/-! Corollary on the least degree for exact balanced independent sets. The
positive integer multiplicities describe arbitrary rational proportions, with
denominator their sum. The distinguished part is coordinate zero. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Filter
open scoped Topology

theorem balanced_least_degree :
    ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (r : ℕ) (_hr : 0 < r) (a : Fin r → ℕ) (b : ℕ)
      (_ha : ∀ i,0 < a i) (_hb : 0 < b) (_hmax : ∀ i,a i ≤ b)
      (p : unitInterval) (_hp : 0 < (p:ℝ)) (_hp' : (p:ℝ) < 1)
      (η Γ δ : ℝ) (_hη : 0 < η) (_hη' : η < 1) (_hΓ : Γ₀ ≤ Γ) (_hδ : 0 < δ) (_hδ' : δ < 1),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        let t := packetCount a (-Real.log (1-(p:ℝ))) (1-η) n
        let k := packetQuotas a b t
        ∃ D : ℕ, IsLeast {D | partiteAchievable (n:=n) p k Γ δ D} D ∧
          c*Real.log n ≤ (D:ℝ) ∧ (D:ℝ) ≤ C*Real.log n := by
  classical
  obtain ⟨Γ₀,hΓ₀,upper⟩ := partite_achievable_upper
  refine ⟨Γ₀,hΓ₀,?_⟩
  intro r hr a b ha hb hmax p hp hp' η Γ δ hη hη' hΓ hδ hδ'
  let A := ∏ i,(a i:ℝ)
  let L := -Real.log (1-(p:ℝ))
  let ρ := 1-η
  let t := packetCount a L ρ
  let d := packetDenominator a b
  let s := fun n => d*t n
  let last := fun n => b*t n
  let h := fun n => ∏ i,a i*t n
  have hA : 0 < A := Finset.prod_pos fun i _ => by exact_mod_cast ha i
  have hL : 0 < L := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp') (by linarith))
  have hρ : 0 < ρ := sub_pos.mpr hη'
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hd : 0 < d := by dsimp [d,packetDenominator]; omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let U := ρ^r/(L*A)
  let B := (ρ/2)^r/(L*A)
  have hU : 0 < U := by dsimp [U]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨ht,est⟩ := packetCount_estimates hr a ha L ρ hL hρ
  have estimates : ∀ᶠ n : ℕ in atTop, B*Real.log n ≤ (t n:ℝ)^r ∧ (t n:ℝ)^r ≤ U*Real.log n := est
  have dim (n) : (h n:ℝ) = A*(t n:ℝ)^r := by simp [h,A,Finset.prod_mul_distrib]
  have hgroup : ∀ᶠ n : ℕ in atTop, 1 ≤ last n ∧ (last n:ℝ) ≤ ((b:ℝ)*U)*Real.log n := by
    filter_upwards [ht.eventually_ge_atTop 1,estimates] with n hn he
    have ht' : (1:ℝ) ≤ t n := by exact_mod_cast hn
    refine ⟨Nat.mul_pos hb hn,?_⟩
    change ((b*t n:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_self_pow₀ ht' hr.ne').trans he.2) (Nat.cast_nonneg _)
  have hedges : ∀ᶠ n : ℕ in atTop, (h n:ℝ)*L ≤ ρ^r*Real.log n := by
    filter_upwards [estimates] with n he
    rw [dim]
    calc A*(t n:ℝ)^r*L ≤ A*(U*Real.log n)*L := by gcongr; exact he.2
         _ = _ := by dsimp [U]; field_simp
  have chance := partite_groups_eventually_succeed (1-(p:ℝ)) (ρ^r) (b*U) δ
    (sub_pos.mpr hp') (by linarith) (pow_lt_one₀ hρ.le hρ' hr.ne') (by positivity) hδ' last h hgroup hedges
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left _ hd) ht
  obtain ⟨c,hc,lower⟩ := partite_achievable_lower r hr p hp hp' (1/d) Γ δ
    (by positivity) (hΓ₀.trans_le hΓ) hδ
  refine ⟨c*B,6*A*U,mul_pos hc hB,by positivity,?_⟩
  filter_upwards [estimates,chance,hst.eventually lower] with n he hg hl
  let quotas := packetQuotas a b (t n)
  have ss : ∑ i,quotas i = s n := packetQuotas_sum a b _
  have quota (i : Fin (r+1)) : 1/(d:ℝ)*(s n:ℝ) ≤ quotas i := by
    have ht0 (j : ℕ) (hj : 0 < j) : (t n:ℝ) ≤ ((j*t n:ℕ):ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ hj
    have base : 1/(d:ℝ)*(s n:ℝ) = (t n:ℝ) := by dsimp [s]; push_cast; field_simp
    rw [base]
    exact Fin.cases (ht0 b hb) (fun j => ht0 (a j) (ha j)) i
  have good : partiteAchievable (n:=n) p quotas Γ δ (6*h n) :=
    upper n r (last n) p (fun j => a j*t n)
      (fun j => (Nat.mul_le_mul_right _ (hmax j)).trans hg.1) Γ δ hΓ hg.2
  have ne : ∃ D, partiteAchievable (n:=n) p quotas Γ δ D := ⟨_,good⟩
  let D := Nat.find ne
  have mem : partiteAchievable (n:=n) p quotas Γ δ D := Nat.find_spec ne
  refine ⟨D,⟨mem,fun _ hm => Nat.find_min' ne hm⟩,?_,?_⟩
  · have hst' : t n ≤ s n := Nat.le_mul_of_pos_left _ hd
    have H := hl quotas ss quota mem
    calc c*B*Real.log n ≤ c*(t n:ℝ)^r := by rw [mul_assoc]; gcongr; exact he.1
         _ ≤ c*(s n:ℝ)^r := by gcongr
         _ ≤ _ := H
  · have H : D ≤ 6*h n := Nat.find_min' ne good
    calc (D:ℝ) ≤ (6:ℝ)*(h n:ℝ) := by exact_mod_cast H
         _ ≤ 6*A*U*Real.log n := by
           rw [dim]
           nlinarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ 6*A by positivity)]

end CliqueSearch.Hypergraph
