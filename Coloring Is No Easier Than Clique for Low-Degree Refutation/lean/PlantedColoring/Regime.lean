import PlantedColoring.DegreeBound

/-! Uniform bounds for the integer palette q = floor(k/2). -/
noncomputable section
open Filter
open scoped Topology
namespace PlantedColoring.Regime

def inRange (ε : ℝ) (n k : ℕ) : Prop :=
  (n:ℝ) ^ (1/2+ε) ≤ k ∧ (k:ℝ) ≤ (n:ℝ)^(2/3-ε)

theorem palette {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, inRange ε n k →
      0 < k/2 ∧ 2*(k/2) ≤ k ∧ (n:ℝ)^(1/2+3*ε/4) ≤ (k/2 : ℕ) ∧ k/2 ≤ n ∧
      (n:ℝ)/((k/2:ℕ):ℝ)^2 ≤ (n:ℝ)^(-ε) := by
  have ht := (tendsto_rpow_atTop (show 0 < ε/4 by linarith)).comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (show 0 < 1/2+ε by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 3, ht'.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n h3 h2 hn
  intro k hk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hk2 : 2 ≤ k := by exact_mod_cast h2.trans hk.1
  have hround : k ≤ 3*(k/2) := by omega
  have hp : 0 < k/2 := by omega
  have hkn : k ≤ n := by
    have hu : (n:ℝ)^(2/3-ε) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show 2/3-ε ≤ 1 by linarith)
    exact_mod_cast hk.2.trans hu
  have hlow : (n:ℝ)^(1/2+3*ε/4) ≤ (k/2:ℕ) := by
    have hh := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hnp.le (1/2+3*ε/4))
    change (n:ℝ)^_ * 3 ≤ (n:ℝ)^_ * (n:ℝ)^(ε/4) at hh
    rw [← Real.rpow_add hnp, show (1/2+3*ε/4)+ε/4=1/2+ε by ring] at hh
    have hround' : (k:ℝ) ≤ 3*((k/2:ℕ):ℝ) := by exact_mod_cast hround
    linarith [hh.trans hk.1]
  refine ⟨hp, by omega, hlow, (Nat.div_le_self ..).trans hkn, ?_⟩
  apply (div_le_iff₀ (by exact pow_pos (by exact_mod_cast hp) _)).mpr
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hnp.le _) hlow 2
  have hmul := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hnp.le (-ε))
  apply le_trans _ hmul
  rw [← Real.rpow_mul_natCast hnp.le, ← Real.rpow_add hnp]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
    (show (1:ℝ) ≤ -ε + (1/2+3*ε/4)*(2:ℕ) by push_cast; linarith)

theorem external_ratio_tends_zero {ε : ℝ} (he : 0 < ε) (k : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, inRange ε n (k n)) :
    Tendsto (fun n : ℕ => (n:ℝ)/((k n/2:ℕ):ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop)
  filter_upwards [palette he,hk] with n hp h
  exact (hp _ h).2.2.2.2

/-- The exponent in the external-vertex estimate in (3). -/
theorem palette_ratio {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, inRange ε n k →
      (n:ℝ)/((k/2:ℕ):ℝ)^2 ≤ (n:ℝ)^(-3*ε/2) := by
  filter_upwards [palette he, eventually_ge_atTop (1:ℕ)] with n hp hn
  intro k hk
  obtain ⟨hq, _, hlo, _, _⟩ := hp k hk
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (div_le_iff₀ (pow_pos (by exact_mod_cast hq) 2)).mpr
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hlo 2
  apply le_trans _ (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hn0.le _))
  rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
  push_cast
  rw [show -3*ε/2+(1/2+3*ε/4)*(2:ℝ)=1 by ring, Real.rpow_one]

end PlantedColoring.Regime
