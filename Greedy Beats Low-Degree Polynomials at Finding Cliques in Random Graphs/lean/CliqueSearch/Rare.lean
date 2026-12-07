import CliqueSearch.Hypercontractivity

/-! The logarithmic Fourier estimate for a rare event in Lemma 2.1. -/
namespace CliqueSearch.BiasedCube
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def event (a : (E → Bool) → Bool) (x : E → Bool) : ℝ := bit (a x)

omit [Fintype E] [DecidableEq E] in
private theorem event_zero_or_one (a : (E → Bool) → Bool) (x : E → Bool) :
    event a x = 0 ∨ event a x = 1 := by cases h : a x <;> simp [event, bit, h]

omit [DecidableEq E] in
private theorem atom_pos' {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x : E → Bool) :
    0 ≤ atom p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [weight, hp.le, hp'.le]

/-- Two applications of weighted Cauchy–Schwarz give Hölder on an event. -/
private theorem event_holder {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (a : (E → Bool) → Bool) (h : (E → Bool) → ℝ) :
    mean p (fun x => event a x * h x)^4 ≤
      mean p (event a)^3 * mean p (fun x => h x ^ 4) := by
  let u := mean p (event a)
  have he (x) : 0 ≤ event a x := (event_zero_or_one a x).elim (by intros; linarith) (by intros; linarith)
  have hwp (x : E → Bool) : 0 ≤ atom p x := atom_pos' hp hp' x
  have hu : 0 ≤ u := Finset.sum_nonneg fun x _ => mul_nonneg (hwp x) (he x)
  have hfirst : mean p (fun x => event a x * h x)^2 ≤
      u * mean p (fun x => event a x * h x^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _; exact mul_nonneg (hwp x) (he x)
    · intro x _; exact mul_nonneg (hwp x) (mul_nonneg (he x) (sq_nonneg _))
    · intros; exact le_of_eq (by ring)
  have hsecond : mean p (fun x => event a x * h x^2)^2 ≤
      u * mean p (fun x => h x^4) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _; exact mul_nonneg (hwp x) (he x)
    · intro x _; exact mul_nonneg (hwp x) (by positivity)
    · intro x _
      change (atom p x * (event a x * h x^2))^2 ≤ (atom p x * event a x) * (atom p x * h x^4)
      rcases event_zero_or_one a x with hh|hh <;> simp [hh] <;> exact le_of_eq (by ring)
  calc
    _ = (mean p (fun x => event a x * h x)^2)^2 := by ring
    _ ≤ (u*mean p (fun x => event a x * h x^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ u^3 * mean p (fun x => h x^4) := by
      nlinarith [mul_le_mul_of_nonneg_left hsecond (sq_nonneg u)]

def tiltedEnergy (p : ℝ) (v : (E → Bool) → ℝ) : ℝ :=
  ∑ S : Finset E, (noiseRadius p ^ S.card * coeff p v S)^2

theorem tiltedEnergy_sq_le {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (a : (E → Bool) → Bool) :
    tiltedEnergy p (event a)^2 ≤ mean p (event a)^3 := by
  classical
  let c := fun S : Finset E => noiseRadius p ^ S.card * coeff p (event a) S
  let h := noisePolynomial p Finset.univ c
  let T := tiltedEnergy p (event a)
  have heq : mean p (fun x => event a x * h x) = T := by
    unfold mean
    dsimp [h, noisePolynomial, T, tiltedEnergy]
    simp only [Finset.powerset_univ, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    calc
      _ = (c S * noiseRadius p ^ S.card) * coeff p (event a) S := by
        unfold coeff mean
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by dsimp [c]; ring
  have h4 : mean p (fun x => h x^4) ≤ T^2 := by
    simpa [h, T, tiltedEnergy, c] using noisy_fourth_le hp hp' Finset.univ c
  have hu : 0 ≤ mean p (event a) := by
    apply Finset.sum_nonneg
    intro x _
    rcases event_zero_or_one a x with hx|hx <;> rw [hx] <;> simp [atom_pos' hp hp']
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow := (event_holder hp hp' a h).trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg hu 3))
  rw [heq] at hpow
  change T^2 ≤ _
  rcases eq_or_lt_of_le hT with h0|h0
  · rw [← h0]; simpa using pow_nonneg hu 3
  · apply le_of_mul_le_mul_right (a := T^2) _ (sq_pos_of_pos h0)
    nlinarith only [hpow]

private theorem inverse_level {r t : ℝ} (hr : 0 < r) (hr' : r < 1) (ht : 0 ≤ t)
    (k : ℕ) (hk : 0 < k) :
    1 / (k : ℝ) ≤ (-8 * Real.log r)/(1+t) + Real.exp ((1+t)/4) * (r^k)^2 := by
  have hl := Real.log_neg hr hr'
  have hden : 0 < 1+t := by linarith
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases h : 1+t ≤ (-8*Real.log r)*k
  · apply le_add_of_le_of_nonneg
    · apply (div_le_div_iff₀ hk' hden).2
      linarith
    · positivity
  · have hpos : 0 ≤ (1+t)/4 + (2*(k:ℝ))*Real.log r := by linarith
    have he : Real.exp ((2*(k:ℝ))*Real.log r) = (r^k)^2 := by
      rw [show (2*(k:ℝ))*Real.log r = (k:ℝ)*Real.log r + (k:ℝ)*Real.log r by ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hr]
      ring
    have hbig := Real.one_le_exp_iff.mpr hpos
    rw [Real.exp_add, he] at hbig
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hfrac : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ hk').2 (by linarith)
    exact hfrac.trans (hbig.trans (le_add_of_nonneg_left (div_nonneg (by linarith) hden.le)))

/-- A concrete constant for the rare-event estimate. -/
def rareConstant (p : ℝ) : ℝ := -8*Real.log (noiseRadius p) + 4*Real.exp (1/4)

/-- First inequality of Lemma 2.1, proved by the biased 2-to-4 estimate
and a low/high Fourier-level cutoff. -/
theorem inverseEnergy_event_le {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (a : (E → Bool) → Bool) (hu : 0 < mean p (event a)) :
    inverseEnergy p (event a) ≤ rareConstant p * mean p (event a) /
      (1 + Real.log (1 / mean p (event a))) := by
  classical
  let u := mean p (event a)
  let r := noiseRadius p
  let t := -(Real.log u)
  let T := tiltedEnergy p (event a)
  let c := coeff p (event a)
  let L := -8*Real.log r
  let z := Real.exp ((1+t)/4)
  have hr : 0 < r := noiseRadius_pos hp hp'
  have hr1 : r < 1 := noiseRadius_lt_one hp hp'
  have hu1 : u ≤ 1 := by
    rw [← mean_one (E := E) p]
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (atom_pos' hp hp' _)
    rcases event_zero_or_one a x with hh|hh <;> simp [hh]
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hu.le hu1)
  have hden : 0 < 1+t := by linarith
  have hL : 0 ≤ L := by dsimp [L]; nlinarith [Real.log_neg hr hr1]
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have htotal : (∑ S : Finset E, (c S)^2) = u := by
    simp only [pow_two]
    rw [← parseval hp hp' (event a) (event a)]
    change mean p _ = mean p _
    unfold mean
    apply Finset.sum_congr rfl
    intro x _
    rcases event_zero_or_one a x with hh|hh <;> simp [hh]
  have hR : inverseEnergy p (event a) ≤ L/(1+t)*u + z*T := by
    unfold inverseEnergy
    calc
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            (L/(1+t)*(c S)^2 + z*(r^S.card*c S)^2) := by
        apply Finset.sum_le_sum
        intro S hS
        have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
        have h := mul_le_mul_of_nonneg_right (inverse_level hr hr1 ht S.card hk) (sq_nonneg (c S))
        change (c S)^2 / (S.card:ℝ) ≤ _
        dsimp only [L,z]
        simp only [div_eq_mul_inv, one_mul, mul_pow] at h ⊢
        linarith only [h]
      _ ≤ ∑ S : Finset E, (L/(1+t)*(c S)^2 + z*(r^S.card*c S)^2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intros; positivity
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htotal]; rfl
  have huExp : Real.exp (-t) = u := by dsimp [t]; rw [neg_neg, Real.exp_log hu]
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : T ≤ Real.exp (-(3/2)*t) := by
    apply (sq_le_sq₀ hT0 (Real.exp_pos _).le).1
    calc
      T^2 ≤ u^3 := tiltedEnergy_sq_le hp hp' a
      _ = _ := by rw [← huExp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hdecay : (1+t) * Real.exp (-(t/4)) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (t/4)]
  have hexp : z*Real.exp (-(3/2)*t) = Real.exp (1/4)*u*Real.exp (-(t/4)) := by
    dsimp [z]
    rw [← huExp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hzT : z*T ≤ 4*Real.exp (1/4)*u/(1+t) := by
    apply (mul_le_mul_of_nonneg_left hT hz).trans
    rw [hexp, le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hdecay (mul_nonneg (Real.exp_pos (1/4)).le hu.le)]
  have hlog : Real.log (1/u) = t := by simp [t, one_div]
  change inverseEnergy p (event a) ≤ (L + 4*Real.exp (1/4))*u/(1+Real.log (1/u))
  rw [hlog]
  apply hR.trans
  calc
    _ ≤ L/(1+t)*u + 4*Real.exp (1/4)*u/(1+t) := by linarith
    _ = _ := by ring

end
end CliqueSearch.BiasedCube
