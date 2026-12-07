import CliqueSearch.FourierTruncationCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace CliqueSearch.FourierTruncation
open Filter
open scoped Topology
noncomputable section

private theorem degree_bounds (s : ℕ) (hs : 1 ≤ s) :
    1/4-(s:ℝ)⁻¹/4 ≤ (cutoffDegree (s.choose 2) s:ℝ)/(s:ℝ)^2 ∧
    (cutoffDegree (s.choose 2) s:ℝ)/(s:ℝ)^2 ≤ 1/4+(Real.sqrt (s:ℝ))⁻¹+(s:ℝ)⁻¹^2 := by
  let t : ℝ := s.choose 2
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by linarith
  have ht : t*2 = (s:ℝ)*((s:ℝ)-1) := by
    have h : (s.choose 2)*2 = s*(s-1) := by simpa using Nat.choose_succ_right_eq s 1
    dsimp only [t]
    exact_mod_cast (show ((s.choose 2:ℕ):ℝ)*2=(s:ℝ)*((s:ℝ)-1) from by
      have := congrArg (Nat.cast (R:=ℝ)) h
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hs,Nat.cast_one] using this)
  have ht2 : t≤(s:ℝ)^2 := by nlinarith [sq_nonneg (s:ℝ)]
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hrs : 0 < Real.sqrt (s:ℝ) := Real.sqrt_pos.mpr hs0
  have hrsq := Real.sq_sqrt hs0.le
  have hl := Nat.le_ceil (t/2+Real.sqrt (t*Real.log s))
  have hu := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t/2+Real.sqrt (t*Real.log s))).le
  have hr : Real.sqrt (t*Real.log s) ≤ (s:ℝ)*Real.sqrt (s:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [mul_pow,hrsq]
      exact mul_le_mul ht2 (Real.log_le_self hs0.le) (Real.log_nonneg hs1) (sq_nonneg _)
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hs0)).mpr
    change _ ≤ (⌈t/2 + Real.sqrt (t*Real.log s)⌉₊ : ℝ)
    calc
      _ = ((s:ℝ)^2-s)/4 := by field_simp
      _ ≤ _ := by linarith [Real.sqrt_nonneg (t*Real.log s)]
  · apply (div_le_iff₀ (sq_pos_of_pos hs0)).mpr
    change (⌈t/2 + Real.sqrt (t*Real.log s)⌉₊ : ℝ) ≤ _
    calc
      _ ≤ (s:ℝ)^2/4 + (s:ℝ)*Real.sqrt (s:ℝ) + 1 := by linarith
      _ = _ := by field_simp; nlinarith [show (s:ℝ)*(Real.sqrt (s:ℝ))^2=(s:ℝ)^2 by rw [hrsq]; ring]

theorem degree_limit (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (cutoffDegree ((s n).choose 2) (s n):ℝ)/(s n:ℝ)^2) atTop (𝓝 (1/4)) := by
  have hr : Tendsto (fun n => (s n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs
  have hi : Tendsto (fun n => (s n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hq : Tendsto (fun n => (Real.sqrt (s n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)
  have lo : Tendsto (fun n => 1/4-(s n:ℝ)⁻¹/4) atTop (𝓝 (1/4)) := by
    simpa using (tendsto_const_nhds (x := (1/4:ℝ))).sub (hi.div_const 4)
  have up : Tendsto (fun n => 1/4+(Real.sqrt (s n:ℝ))⁻¹+(s n:ℝ)⁻¹^2) atTop (𝓝 (1/4)) := by
    simpa using ((tendsto_const_nhds (x := (1/4:ℝ))).add hq).add (hi.pow 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    ((hs.eventually_ge_atTop 1).mono fun n hn => (degree_bounds (s n) hn).1)
    ((hs.eventually_ge_atTop 1).mono fun n hn => (degree_bounds (s n) hn).2)

end
end CliqueSearch.FourierTruncation
