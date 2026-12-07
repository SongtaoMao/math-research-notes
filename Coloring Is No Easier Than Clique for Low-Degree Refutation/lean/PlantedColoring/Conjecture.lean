import PlantedColoring.Paper

/-! The explicit degree that separates the conjectured threshold from
the admissible range of Theorem 1.1. -/

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PlantedColoring.Conjecture
open DegreeBound Fourier GraphLaw MainTheorem

/-- The floor of the three-halves power of the natural logarithm. -/
def degree (n : ℕ) : ℕ := ⌊(logSize n) ^ (3/2 : ℝ)⌋₊

/-- The extra square of the iterated logarithm is absorbed by the half power. -/
theorem degree_admissible : admissible degree := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hL : Tendsto logSize atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp_tendsto hL
  have hh := hsmall.bound (Real.sqrt_pos.mpr hc)
  filter_upwards [hh,hL.eventually_ge_atTop 2] with n h hn
  let L := logSize n
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hl0 : 0 < Real.log L := Real.log_pos (by dsimp [L]; linarith)
  change ‖Real.log L‖ ≤ Real.sqrt c * ‖L ^ (1/4:ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at h
  have hp : (degree n : ℝ) ≤ L ^ (3/2 : ℝ) := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have hsq : (Real.log L)^2 ≤ (Real.sqrt c * L ^ (1/4:ℝ))^2 :=
    pow_le_pow_left₀ hl0.le h 2
  have hpow : L ^ (3/2:ℝ) * (Real.sqrt c * L ^ (1/4:ℝ))^2 = c * L^2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_mul_natCast hL0.le]
    calc
      _ = c * (L^(3/2:ℝ) * L^((1/4:ℝ)*(2:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs, scale, abs_sq, div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (sq_pos_of_pos hl0)).mpr
    ((mul_le_mul hp hsq (sq_nonneg _) (Real.rpow_nonneg hL0.le _)).trans_eq hpow)

/-- This admissible degree grows strictly faster than the logarithm. -/
theorem log_littleO_degree : logSize =o[atTop] (fun n => (degree n : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hL : Tendsto logSize atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hL
  filter_upwards [hL.eventually_ge_atTop 2,hR.eventually_ge_atTop (2/c)] with n hn hr
  let L := logSize n
  have hL0 : 0 < L := by dsimp [L]; linarith
  change 2/c ≤ L^(1/2:ℝ) at hr
  have hlarge : 2 ≤ L^(1/2:ℝ) * c := (div_le_iff₀ hc).mp hr
  have hfactor : L^(3/2:ℝ) = L*L^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have hone : 1 ≤ L^(1/2:ℝ) :=
    Real.one_le_rpow (by dsimp [L]; linarith) (by norm_num)
  have h2 : 2 ≤ L^(3/2:ℝ) := by
    rw [hfactor]
    exact hn.trans (le_mul_of_one_le_right hL0.le hone)
  have hf : L^(3/2:ℝ) < (degree n:ℝ)+1 := Nat.lt_floor_add_one _
  have hhalf : L^(3/2:ℝ) ≤ 2*(degree n:ℝ) := by linarith
  have ha := mul_le_mul_of_nonneg_left hlarge hL0.le
  have hb := mul_le_mul_of_nonneg_left hhalf hc.le
  rw [hfactor] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0, Nat.abs_cast]
  nlinarith only [ha, hb]

/-- For this specific degree, Theorem 1.1 precludes a weak refuter at
every color count at least a fixed power above the square-root scale. -/
theorem no_weak_at_three_halves
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ (c : (n : ℕ) → Finset (Edge (Fin n)) → ℝ) (B : ℝ),
      ∀ᶠ n in atTop,
        uniform (expansion (degreeFamily (degree n)) (c n)) = 0 ∧
        uniform (fun x => (expansion (degreeFamily (degree n)) (c n) x)^2) ≤ B ∧
        ∀ x, (graph x).Colorable (k n) →
          1 ≤ expansion (degreeFamily (degree n)) (c n) x :=
  Paper.no_weak_refutation hδ k degree degree_admissible hk

end PlantedColoring.Conjecture
