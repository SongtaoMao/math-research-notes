import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! The probability that an eligible vertex is missing in at least one group
goes to zero on the stated logarithmic range. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Filter
open scoped Topology

theorem partite_groups_eventually_succeed (q θ M δ : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hθ : θ < 1) (hM : 0 < M) (hδ : δ < 1) (k h : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n:ℝ) ≤ M*Real.log n)
    (hh : ∀ᶠ n : ℕ in atTop, (h n:ℝ)*(-Real.log q) ≤ θ*Real.log n) :
    ∀ᶠ n : ℕ in atTop, k n ≤ n ∧
      δ ≤ 1-(k n:ℝ)*Real.exp (-((n/(k n):ℕ):ℝ)*q^(h n)) := by
  have le₂ := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1-θ by linarith)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have le₁ := Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hk,hh,eventually_ge_atTop 1,le₂.bound (show 0 < (1-δ)/(2*M^2) by positivity),
    le₁.bound (show 0 < 1/M by positivity)] with n hk hh hn h₂ h₁
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have kpos : 0 < (k n:ℝ) := by exact_mod_cast hk.1
  have lg := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  change ‖Real.log n‖ ≤ (1/M)*‖(n:ℝ)‖ at h₁
  rw [Real.norm_of_nonneg lg,Real.norm_of_nonneg N.le] at h₁
  have kr : (k n:ℝ) ≤ n := hk.2.trans (by
    calc M*Real.log n ≤ M*((1/M)*n) := mul_le_mul_of_nonneg_left h₁ hM.le
         _ = _ := by field_simp)
  have kn : k n ≤ n := by exact_mod_cast kr
  refine ⟨kn,?_⟩
  have dpos : 1 ≤ n / k n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using kn)
  have man : n ≤ 2*(n/k n)*(k n) := by
    have hh := Nat.mod_add_div n (k n)
    have hm := Nat.mod_lt n (show 0 < k n by omega)
    have hh' := Nat.mul_le_mul_right (k n) dpos
    nlinarith
  have man' : (n:ℝ) ≤ 2*((n/k n:ℕ):ℝ)*(k n:ℝ) := by exact_mod_cast man
  have surv : (n:ℝ)^(-θ) ≤ q^(h n) := by
    rw [Real.rpow_def_of_pos N, ← Real.exp_log hq, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have power : (n:ℝ)^(1-θ) ≤ 2*((n/k n:ℕ):ℝ)*(k n:ℝ)*q^(h n) := by
    rw [sub_eq_add_neg,Real.rpow_add N,Real.rpow_one]
    exact mul_le_mul man' surv (Real.rpow_nonneg N.le _) (by positivity)
  change ‖Real.log n^(2:ℝ)‖ ≤ (1-δ)/(2*M^2)*‖(n:ℝ)^(1-θ)‖ at h₂
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity)] at h₂
  have small : 2*(k n:ℝ)^2 ≤ (1-δ)*(n:ℝ)^(1-θ) := by
    have h := pow_le_pow_left₀ kpos.le hk.2 2
    have h' := (le_div_iff₀ (by positivity : 0 < 2*M^2)).mp
      (show (Real.log n)^2 ≤ (1-δ)*(n:ℝ)^(1-θ)/(2*M^2) by simpa only [div_mul_eq_mul_div] using h₂)
    nlinarith only [h,h']
  let x := ((n/k n:ℕ):ℝ)*q^(h n)
  have xpos : 0 < x := mul_pos (by exact_mod_cast dpos) (pow_pos hq _)
  have xbig : (k n:ℝ) ≤ (1-δ)*x := by
    apply le_of_mul_le_mul_right (a:=2*(k n:ℝ)) _ (by positivity)
    dsimp [x]
    nlinarith only [small.trans (mul_le_mul_of_nonneg_left power (sub_nonneg.mpr hδ.le))]
  have hE := Real.add_one_le_exp x
  have prob : (k n:ℝ)*Real.exp (-x) ≤ 1-δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact xbig.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hδ.le))
  dsimp [x] at prob
  rw [neg_mul]
  linarith

end CliqueSearch.Hypergraph
