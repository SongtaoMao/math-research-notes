import CliqueSearch.CliqueHull
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Averaging the cubic inequality over auxiliary random weights and removing
the number of independent blocks from the resulting bound. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory

theorem cappedHull_norm_sq_le {n m : ℕ} {G : Graph n} {v : Point n}
    (hv : v ∈ cappedHull G m) : ‖v‖^2 ≤ m := by
  have hball : v ∈ Metric.closedBall 0 (Real.sqrt m) := by
    apply (convexHull_min (t := Metric.closedBall 0 (Real.sqrt m)) ?_ (convex_closedBall ..)) hv
    rintro _ ⟨S, ⟨_, hs⟩, rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,← Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    apply (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [cliqueVector,apply_ite,Finset.sum_boole] using (show (S.card:ℝ) ≤ m by exact_mod_cast hs)
  have hh := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mpr
    (show ‖v‖ ≤ Real.sqrt m by simpa using hball)
  simpa using hh

theorem average_cubic_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {K : ℝ} (hK : 0 ≤ K) {mass J : Ω → ℝ}
    (hm : Integrable mass ν) (hJ : Integrable J ν) (hn : ∀ w, 0 ≤ J w)
    (h : ∀ w, mass w ≤ K * (1 + J w)^(1/3:ℝ)) :
    (∫ w, mass w ∂ν) ≤ K * (1 + ∫ w, J w ∂ν)^(1/3:ℝ) := by
  let g := fun w => 1 + J w
  have hg : Integrable g ν := (integrable_const (1:ℝ)).add hJ
  have hg₁ (w) : 1 ≤ g w := by dsimp [g]; linarith [hn w]
  have cont := Real.continuous_rpow_const (by norm_num : 0 ≤ (1/3:ℝ))
  have hr : Integrable (fun w => (g w)^(1/3:ℝ)) ν := by
    apply hg.mono' (cont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hg₁ w]) _)]
    exact Real.rpow_le_self_of_one_le (hg₁ w) (by norm_num)
  have hjensen := (Real.concaveOn_rpow (by norm_num : 0 ≤ (1/3:ℝ))
    (by norm_num : (1/3:ℝ) ≤ 1)).le_map_integral cont.continuousOn isClosed_Ici
    (ae_of_all ν fun w => show 0 ≤ g w by linarith [hg₁ w]) hg hr
  have hmean := integral_mono hm (hr.const_mul K) h
  rw [integral_const_mul] at hmean
  apply hmean.trans
  apply mul_le_mul_of_nonneg_left _ hK
  simpa [g, integral_add (integrable_const (1:ℝ)) hJ] using hjensen

theorem ceil_reciprocal_mass {η : ℝ} (h : 0 < η) (h1 : η ≤ 1) :
    1 ≤ η * (⌈1/η⌉₊ : ℝ) ∧ η * (⌈1/η⌉₊ : ℝ) ≤ 2 := by
  have lo := Nat.le_ceil (1/η)
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 1/η by positivity)
  have hdiv : η * (1/η) = 1 := by field_simp
  constructor
  · simpa only [hdiv] using mul_le_mul_of_nonneg_left lo h.le
  · have hh := mul_lt_mul_of_pos_left hi h
    rw [mul_add, hdiv, mul_one] at hh
    linarith

theorem amplified_mass_of_cubic {η B k a C L J : ℝ}
    (hη : 0 ≤ η) (hB : η * B ≤ 2) (ha : 0 < a) (hC : 0 ≤ C)
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hB' : 0 ≤ B)
    (h : a*k ≤ C*(1+L*B*J)^(1/3:ℝ)) :
    η*k^3 ≤ (C/a)^3 * max 1 (2*L) * (η+J) := by
  have ht : 0 ≤ 1+L*B*J := by positivity
  have heq : ((1+L*B*J)^(1/3:ℝ))^3 = 1+L*B*J := by
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  have hcube := pow_le_pow_left₀ (mul_nonneg ha.le hk) h 3
  rw [mul_pow,mul_pow,heq] at hcube
  have hbound : k^3 ≤ (C/a)^3*(1+L*B*J) := by
    rw [div_pow,div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha _)]
    simpa [mul_comm] using hcube
  have hscale : η*(1+L*B*J) ≤ max 1 (2*L)*(η+J) := by
    have h₀ := mul_le_mul_of_nonneg_right (le_max_left 1 (2*L)) hη
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 (2*L)) hJ
    have h₂ := mul_le_mul_of_nonneg_right hB (mul_nonneg hL hJ)
    nlinarith
  calc
    _ ≤ η*((C/a)^3*(1+L*B*J)) := mul_le_mul_of_nonneg_left hbound hη
    _ = (C/a)^3*(η*(1+L*B*J)) := by ring
    _ ≤ (C/a)^3*(max 1 (2*L)*(η+J)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

end CliqueSearch
