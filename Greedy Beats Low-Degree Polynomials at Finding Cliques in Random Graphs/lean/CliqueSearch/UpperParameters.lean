import CliqueSearch.Theorem11
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! Eventual parameter choices for the disjoint blocks in the upper bound. -/
noncomputable section
open Filter
open scoped Topology
namespace CliqueSearch

private theorem slack_power {p ε N : ℝ} {s : ℕ} (hp : 0 < p) (hp' : p < 1)
    (hN : 0 < N) (hs : (s:ℝ) ≤ (2-ε)*Real.logb (1/p) N) :
    1 ≤ p^(s.choose 2)*(N^(1-ε/2))^s := by
  have hlogp := Real.log_neg hp hp'
  have hsl : (s:ℝ)*(-Real.log p) ≤ (2-ε)*Real.log N := by
    apply (le_div_iff₀ (neg_pos.mpr hlogp)).mp
    simpa [Real.logb, one_div, Real.log_inv, mul_div_assoc] using hs
  have ht : 2*s.choose 2 ≤ s*s := by
    have eqn : s.choose 2*2 = s*(s-1) := by simpa using Nat.choose_succ_right_eq s 1
    rw [Nat.mul_comm 2,eqn]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have ht' : 2*((s.choose 2:ℕ):ℝ) ≤ (s:ℝ)*s := by exact_mod_cast ht
  apply (Real.log_nonneg_iff (mul_pos (pow_pos hp _) (pow_pos (Real.rpow_pos_of_pos hN _) _))).mp
  rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ (Real.rpow_pos_of_pos hN _).ne'),
    Real.log_pow, Real.log_pow, Real.log_rpow hN]
  nlinarith only [mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg s),
    mul_le_mul_of_nonpos_right ht' hlogp.le]

/-- Choose enough blocks to suppress the empty event, but only enough vertices in
each block to absorb the possible overlap with ten previously exposed cliques. -/
theorem eventual_block_parameters_upto (H : ℕ) (hH : 1 ≤ H) {p ε : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : 0 < ε) (he' : ε < 2) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsl : ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb (1/p) n) :
    ∀ᶠ n : ℕ in atTop, ∃ (B m : ℕ) (q : ℝ),
      0 < B ∧ B*m ≤ n ∧ 0 < s n ∧ s n ≤ m ∧
      0 < 1/Real.log n ∧ 1/Real.log n ≤ 1/2 ∧ 1 ≤ (B:ℝ)*(1/Real.log n)^2 ∧
      1 ≤ q ∧ 1 ≤ p^((s n).choose 2)*q^(s n) ∧ (H:ℝ)*(s n:ℝ)*s n*q ≤ (m:ℝ)/2 := by
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hHpos : (0:ℝ) < H := by linarith
  let δ := ε/2
  let K := (2-ε)/(-Real.log p) + 1
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ < 1 := by dsimp [δ]; linarith
  have hpLog := Real.log_neg hp hp'
  have hK : 1 ≤ K := by dsimp [K]; linarith [div_nonneg (sub_nonneg.mpr he'.le) (neg_nonneg.mpr hpLog.le)]
  have hK2 : 0 < 42*K^2*(H:ℝ)^2 := by positivity
  have rate := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hd).def (inv_pos.mpr hK2)
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hsl, hs.eventually_ge_atTop 1, eventually_ge_atTop 1, hlog,
    tendsto_natCast_atTop_atTop.eventually rate] with n hsl hspos hn hl rate
  let L := Real.log (n:ℝ)
  let q := (n:ℝ)^(1-δ)
  let B := ⌈L^2⌉₊
  let m := ⌈20*(s n:ℝ)^2*q*(H:ℝ)^2⌉₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl' : 2 ≤ L := hl
  have hq : 1 ≤ q := Real.one_le_rpow hn' (sub_nonneg.mpr hd'.le)
  have hq' : 0 ≤ q := by linarith
  have hs' : 1 ≤ (s n:ℝ) := by exact_mod_cast hspos
  have hsL : (s n:ℝ) ≤ K*L := by
    calc
      _ ≤ ((2-ε)/(-Real.log p))*L := by
        convert hsl using 1
        simp only [Real.logb,one_div,Real.log_inv,L]
        ring
      _ ≤ _ := by dsimp [K]; nlinarith
  have hB : L^2 ≤ (B:ℝ) := Nat.le_ceil _
  have hm : 20*(s n:ℝ)^2*q*(H:ℝ)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hB' : (B:ℝ) ≤ 2*L^2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^2)).le.trans (by nlinarith)
  have hg : 1 ≤ (s n:ℝ)^2*q := one_le_mul_of_one_le_of_one_le (by nlinarith) hq
  have hgH : 1 ≤ (s n:ℝ)^2*q*(H:ℝ)^2 := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hH1)
  have hm' : (m:ℝ) ≤ 21*(s n:ℝ)^2*q*(H:ℝ)^2 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*(s n:ℝ)^2*q*(H:ℝ)^2)).le.trans (by linarith)
  have hLpow : 42*K^2*(H:ℝ)^2*L^4 ≤ (n:ℝ)^δ := by
    have hrate : L^4 ≤ (42*K^2*(H:ℝ)^2)⁻¹*(n:ℝ)^δ := by
      simpa only [Real.norm_eq_abs,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
        abs_of_nonneg (by positivity : 0 ≤ (Real.log (n:ℝ))^4),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),L] using rate
    calc
      (42*K^2*(H:ℝ)^2)*L^4 ≤ (42*K^2*(H:ℝ)^2)*((42*K^2*(H:ℝ)^2)⁻¹*(n:ℝ)^δ) := mul_le_mul_of_nonneg_left hrate hK2.le
      _ = (n:ℝ)^δ := by rw [←mul_assoc,mul_inv_cancel₀ hK2.ne',one_mul]
  have hBm : (B:ℝ)*m ≤ n := by
    calc
      _ ≤ (2*L^2)*(21*(s n:ℝ)^2*q*(H:ℝ)^2) := mul_le_mul hB' hm' (Nat.cast_nonneg _) (by positivity)
      _ ≤ (42*K^2*(H:ℝ)^2*L^4)*q := by
        have hsSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hsL 2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hsSq) (show 0 ≤ 42*L^2*q*(H:ℝ)^2 by positivity)]
      _ ≤ (n:ℝ)^δ * q := mul_le_mul_of_nonneg_right hLpow hq'
      _ = _ := by rw [show q = (n:ℝ)^(1-δ) from rfl, ← Real.rpow_add (by linarith : 0 < (n:ℝ))]
                  simp
  refine ⟨B,m,q,?_,by exact_mod_cast hBm,hspos,?_,?_,?_,?_,hq,slack_power hp hp' (by linarith) hsl,?_⟩
  · have : 0 < (B:ℝ) := by nlinarith
    exact_mod_cast this
  · have hsq := mul_le_mul_of_nonneg_left hq (sq_nonneg (s n:ℝ))
    have : (s n:ℝ) ≤ m := by nlinarith only [hm,hs',hsq, mul_le_mul_of_nonneg_left (one_le_pow₀ hH1 (n:=2)) (show 0 ≤ (s n:ℝ)^2*q by positivity), mul_nonneg (Nat.cast_nonneg (α:=ℝ) (s n)) (sub_nonneg.mpr hs')]
    exact_mod_cast this
  · exact one_div_pos.mpr (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) hl'
  · change 1 ≤ (B:ℝ) * (1/L)^2
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity : 0 < L^2)]
    simpa using hB
  · have hHle : (H:ℝ) ≤ 10*(H:ℝ)^2 := by nlinarith [mul_nonneg hHpos.le (sub_nonneg.mpr hH1)]
    nlinarith only [hm,mul_le_mul_of_nonneg_right hHle (show 0 ≤ (s n:ℝ)^2*q by positivity)]

theorem eventual_block_parameters {p ε : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : 0 < ε) (he' : ε < 2) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hsl : ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb (1/p) n) :
    ∀ᶠ n : ℕ in atTop, ∃ (B m : ℕ) (q : ℝ),
      0 < B ∧ B*m ≤ n ∧ 0 < s n ∧ s n ≤ m ∧
      0 < 1/Real.log n ∧ 1/Real.log n ≤ 1/2 ∧ 1 ≤ (B:ℝ)*(1/Real.log n)^2 ∧
      1 ≤ q ∧ 1 ≤ p^((s n).choose 2)*q^(s n) ∧ 10*(s n:ℝ)*s n*q ≤ (m:ℝ)/2 :=
  eventual_block_parameters_upto 10 (by decide) hp hp' he he' s hs hsl

end CliqueSearch
