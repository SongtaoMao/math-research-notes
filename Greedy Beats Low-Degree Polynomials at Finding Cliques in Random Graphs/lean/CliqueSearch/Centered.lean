import CliqueSearch.Gate
import CliqueSearch.Moments
import Mathlib.Data.Nat.Choose.Sum

/-! A tenth moment bound for sums of independent, centered variables on finite spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CliqueSearch

/-- Expand one more summand by the binomial theorem and use independence. -/
private theorem moment_add {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X Y : Ω → ℝ) (hi : IndepFun X Y ν) (k : ℕ) :
    (∫ ω, (X ω+Y ω)^k ∂ν) =
      ∑ i ∈ Finset.range (k+1), (∫ ω, (X ω)^i ∂ν)*(∫ ω, (Y ω)^(k-i) ∂ν)*k.choose i := by
  simp_rw [add_pow]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  have h := hi.comp (φ := fun x : ℝ => x^i) (ψ := fun y : ℝ => y^(k-i)) (by fun_prop) (by fun_prop)
  rw [integral_mul_const]
  congr 1
  exact h.integral_fun_mul_eq_mul_integral Integrable.of_finite.aestronglyMeasurable
    Integrable.of_finite.aestronglyMeasurable

/-- One summand has mean zero, so the first new term in the binomial
    expansion has index two. Its contribution grows as r*u^(k/2-1). -/
theorem moment_step (x y : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 10)
    (r K C u : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K) (hC : 1 ≤ C) (hCK : 1024*K ≤ C^2)
    (hu : 1 ≤ u) (hx0 : x 0 = 1) (hx1 : x 1 = 0)
    (hx : ∀ i, 2 ≤ i → i ≤ k → |x i| ≤ K*r)
    (hy : ∀ i, i ≤ k → |y i| ≤ C^i*u^(i/2)) :
    |∑ i ∈ Finset.range (k+1), x i*y (k-i)*k.choose i| ≤ C^k*(u+r)^(k/2) := by
  let d := k/2-1
  let A := K*r * (C^(k-2)*u^d)
  have hC₀ : 0 ≤ C := by linarith
  have hu₀ : 0 ≤ u := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have per (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      |x i*y (k-i)*k.choose i| ≤ (if i=0 then |y k| else 0) + A*k.choose i := by
    have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
    by_cases iz : i=0
    · subst i; simp [hx0, hA]
    by_cases io : i=1
    · subst i; simp [hx1]; positivity
    have hi' : 2 ≤ i := by omega
    have yb : |y (k-i)| ≤ C^(k-2)*u^d := by
      apply (hy _ (Nat.sub_le ..)).trans
      apply mul_le_mul (pow_le_pow_right₀ hC (by omega)) (pow_le_pow_right₀ hu (by dsimp [d]; omega))
        (pow_nonneg hu₀ _) (pow_nonneg hC₀ _)
    simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k.choose i)), if_neg iz, zero_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hx i hi' hik) yb (abs_nonneg _) (mul_nonneg hK hr))
      (Nat.cast_nonneg _)
  have hc : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by exact_mod_cast Nat.sum_range_choose k
  have hadd : A*2^k ≤ C^k * (r*u^d) := by
    have hb : (2:ℝ)^k ≤ 1024 := by
      exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hk').trans_eq (by norm_num)
    have h := mul_le_mul_of_nonneg_right hCK (by positivity : 0 ≤ C^(k-2)*(r*u^d))
    have he : C^(k-2)*C^2 = C^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    calc
      _ ≤ A*1024 := mul_le_mul_of_nonneg_left hb hA
      _ = (1024*K)*(C^(k-2)*(r*u^d)) := by dsimp [A]; ring
      _ ≤ C^2*(C^(k-2)*(r*u^d)) := h
      _ = _ := by rw [← he]; ring
  have hd : k/2 = d+1 := by dsimp [d]; omega
  have hg : u^(k/2)+r*u^d ≤ (u+r)^(k/2) := by
    rw [hd, pow_succ, pow_succ]
    calc
      _ = u^d*(u+r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu₀ (le_add_of_nonneg_right hr) _)
        (add_nonneg hu₀ hr)
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), ((if i=0 then |y k| else 0)+A*k.choose i) := Finset.sum_le_sum per
    _ = |y k|+A*2^k := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc]; simp
    _ ≤ C^k*u^(k/2)+C^k*(r*u^d) := add_le_add (hy _ le_rfl) hadd
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hg (pow_nonneg hC₀ _)

/-- The centered moment of every order k ≤ 10 is O((1 + |S| r)^⌊k/2⌋)
    when each summand has moments of orders 2 through 10 bounded by K r. -/
theorem independent_centered_moments {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : ι → Ω → ℝ) (hi : iIndepFun X ν)
    (r K C : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K) (hC : 1 ≤ C) (hCK : 1024*K ≤ C^2)
    (hmean : ∀ i, ∫ ω, X i ω ∂ν = 0)
    (hm : ∀ i k, 2 ≤ k → k ≤ 10 → |∫ ω, (X i ω)^k ∂ν| ≤ K*r)
    (S : Finset ι) (k : ℕ) (hk : k ≤ 10) :
    |∫ ω, ((∑ i ∈ S, X i) ω)^k ∂ν| ≤ C^k * (1+S.card*r)^(k/2) := by
  classical
  have mX (i : ι) : Measurable (X i) := .of_discrete
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp
    positivity
  | @insert i S hnot ih =>
    have hC₀ : 0 ≤ C := by linarith
    have hu : 1 ≤ 1+(S.card:ℝ)*r := le_add_of_nonneg_right (by positivity)
    rcases k with _ | (_ | k)
    · simp
    · change |∫ ω, ((∑ a ∈ insert i S, X a) ω)^1 ∂ν| ≤ C^1 * _^0
      simp only [pow_one, pow_zero, mul_one, Finset.sum_apply]
      rw [integral_finsetSum (insert i S) (f := X) (fun _ _ => Integrable.of_finite)]
      simp [hmean, hC₀]
    · let j := k+2
      have ind := (hi.indepFun_finsetSum_of_notMem mX hnot).symm
      have binom := moment_add ν (X i) (∑ a ∈ S, X a) ind j
      rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      change |∫ ω, (X i ω + (∑ a ∈ S, X a) ω)^j ∂ν| ≤ C^j*(1+((S.card:ℝ)+1)*r)^(j/2)
      rw [binom, show 1+((S.card:ℝ)+1)*r = (1+S.card*r)+r by ring]
      exact moment_step _ _ j (by dsimp [j]; omega) hk r K C _ hr hK hC hCK hu (by simp)
        (by simpa using hmean i) (fun a ha ha' => hm i a ha (ha'.trans hk)) (fun a ha => ih a (ha.trans hk))

theorem centered_count_power (z k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hk : 1 ≤ k) (hk' : k ≤ 10) : |((z:ℝ)-r)^k| ≤ r+(z:ℝ)^10 := by
  rw [abs_pow]
  cases z with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hr, zero_pow (by decide : 10 ≠ 0), add_zero]
    simpa only [pow_one] using pow_le_pow_of_le_one hr hr' hk
  | succ z =>
    have h1 : (1:ℝ) ≤ ((z+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ z+1 by omega)
    have h0 : 0 ≤ ((z+1:ℕ):ℝ)-r := by linarith
    rw [abs_of_nonneg h0]
    apply (pow_le_pow_left₀ h0 (sub_le_self _ hr) k).trans
    exact (pow_le_pow_right₀ h1 hk').trans (le_add_of_nonneg_left hr)

theorem shifted_tenth (z : ℝ) : (1-z)^10 ≤ 1024*(1+z^10) := by
  have h : |1-z| ≤ 1+|z| := by
    simpa [sub_eq_add_neg] using abs_add_le (1:ℝ) (-z)
  have abs10 (x : ℝ) : |x|^10 = x^10 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← abs10 (1-z), ← abs10 z]
  by_cases hz : |z| ≤ 1
  · have h₁ := pow_le_pow_left₀ (abs_nonneg _) (show |1-z| ≤ 2 by linarith) 10
    nlinarith [show 0 ≤ |z|^10 by positivity]
  · have h₁ := pow_le_pow_left₀ (abs_nonneg _) (show |1-z| ≤ 2*|z| by linarith) 10
    rw [mul_pow] at h₁; norm_num at h₁; linarith

/-- Convert the factorial estimate for order ten into a raw tenth moment of
    order r. The numerical constant here is independent of all graph parameters. -/
theorem raw_tenth_moment {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : Ω → ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hmean : (∫ ω, (Z ω : ℝ) ∂ν) = r)
    (hf : (∫ ω, ((Z ω).descFactorial 10 : ℝ) ∂ν) ≤ r*(2*r)^9) :
    (∫ ω, (Z ω:ℝ)^10 ∂ν) ≤ (18^9+2^19)*r := by
  calc
    _ ≤ ∫ ω, (18:ℝ)^9*(Z ω:ℝ)+(2:ℝ)^10*((Z ω).descFactorial 10:ℝ) ∂ν := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro ω
      dsimp only
      exact_mod_cast tenth_power_le_factorial (Z ω)
    _ ≤ _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul, hmean]
      have hpow : (2*r)^9 ≤ (2:ℝ)^9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
      linarith [(mul_le_mul_of_nonneg_left hpow hr).trans_eq (mul_comm _ _)]

/-- The moment input of the gate follows from independent sparse integer
    counts. K and C are absolute when the one-block tenth moment is O(r). -/
theorem prefix_tenth_moment {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : ι → Ω → ℕ) (hi : iIndepFun Z ν)
    (r K C : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hCK : 1024*(1+K) ≤ C^2)
    (hmean : ∀ i, (∫ ω, (Z i ω : ℝ) ∂ν) = r)
    (hraw : ∀ i, (∫ ω, (Z i ω : ℝ)^10 ∂ν) ≤ K*r) (S : Finset ι) :
    (∫ ω, (1+S.card*r-∑ i ∈ S, (Z i ω : ℝ))^10 ∂ν) ≤
      (1024*(1+C^10)) * (1+S.card*r)^5 := by
  classical
  let X := fun i ω => (Z i ω:ℝ)-r
  have ind : iIndepFun X ν := hi.comp (fun _ (z:ℕ) => (z:ℝ)-r) (fun _ => .of_discrete)
  have means (i) : (∫ ω, X i ω ∂ν) = 0 := by
    dsimp [X]
    rw [integral_sub Integrable.of_finite (integrable_const _), hmean]; simp
  have centered (i k) (hk : 2 ≤ k) (h10 : k ≤ 10) :
      |∫ ω, (X i ω)^k ∂ν| ≤ (1+K)*r := by
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ ω, r+(Z i ω:ℝ)^10 ∂ν := integral_mono Integrable.of_finite Integrable.of_finite
        (fun ω => centered_count_power _ _ r hr hr' (by omega) h10)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul]
        linarith [hraw i]
  let Y := ∑ i ∈ S, X i
  have M := independent_centered_moments ν X ind r (1+K) C hr (by linarith) hC hCK means centered S 10 le_rfl
  change |∫ ω, (Y ω)^10 ∂ν| ≤ C^10*(1+S.card*r)^5 at M
  have eq (ω) : 1+S.card*r-∑ i ∈ S, (Z i ω:ℝ) = 1-Y ω := by
    simp [Y,X,Finset.sum_sub_distrib]; ring
  simp_rw [eq]
  calc
    _ ≤ ∫ ω, 1024*(1+(Y ω)^10) ∂ν := integral_mono Integrable.of_finite Integrable.of_finite
      (fun ω => shifted_tenth _)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite,
        integral_const, probReal_univ, one_smul]
      have hu : (1:ℝ) ≤ (1+S.card*r)^5 := one_le_pow₀
        (show (1:ℝ) ≤ 1+S.card*r from le_add_of_nonneg_right (by positivity))
      nlinarith [(le_abs_self _).trans M]

/-- Combined gate budget from the first, second and tenth factorial moments.
    The same numerical constant works for every number of independent blocks. -/
theorem gate_budget_from_factorial_moments :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
      {B : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : Fin B → Ω → ℕ)
      (_hi : iIndepFun Z ν) (r : ℝ) (_hr : 0 ≤ r) (_hr' : r ≤ 1)
      (_hm : ∀ b, (∫ ω, (Z b ω : ℝ) ∂ν) = r)
      (_h₂ : ∀ b, (∫ ω, ((Z b ω).descFactorial 2 : ℝ) ∂ν) ≤ 2*r^2)
      (_h₁₀ : ∀ b, (∫ ω, ((Z b ω).descFactorial 10 : ℝ) ∂ν) ≤ r*(2*r)^9),
      (∫ ω, ∑ b : Fin B, (Z b ω:ℝ)^2 *
        (blockWeight (1+b.val*r) (∑ j ∈ Finset.univ.filter (· < b), (Z j ω:ℝ)))^2 ∂ν) ≤ K₀ := by
  classical
  let K := (18:ℝ)^9+2^19
  let C := 1024*(1+K)
  let L := 1024*(1+C^10)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCK : 1024*(1+K) ≤ C^2 := by
    change C ≤ C^2
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr hC)]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨2*3*(4+4*L), by positivity, ?_⟩
  intro Ω m f se B ν pr Z hi r hr hr' hm h₂ h₁₀
  let Y := fun b ω => (Z b ω:ℝ)
  have hY : iIndepFun Y ν := hi.comp (fun _ (z:ℕ) => (z:ℝ)) (fun _ => .of_discrete)
  have raw b : (∫ ω, (Z b ω:ℝ)^10 ∂ν) ≤ K*r := raw_tenth_moment ν (Z b) r hr hr' (hm b) (h₁₀ b)
  have hz2 (z : ℕ) : (z:ℝ)^2 = (z:ℝ)+(z.descFactorial 2:ℝ) := by
    cases z with
    | zero => norm_num [Nat.descFactorial]
    | succ z => simp [Nat.descFactorial]; ring
  have m2 (b) : (∫ ω, (Y b ω)^2 ∂ν) ≤ 3*r := by
    change (∫ ω, (Z b ω:ℝ)^2 ∂ν) ≤ _
    simp_rw [hz2]
    rw [integral_add Integrable.of_finite Integrable.of_finite, hm]
    nlinarith [h₂ b, mul_nonneg hr (sub_nonneg.mpr hr')]
  have H := independent_block_energy ν Y (fun _ => .of_discrete) hY r 3 (4+4*L)
    hr hr' (by norm_num) (by positivity) (fun _ => Integrable.of_finite) m2
  apply (by simpa [Y, Finset.sum_apply] using H : _)
  intro b
  let S := Finset.univ.filter (fun j : Fin B => j < b)
  have hc : S.card = b.val := by
    rw [show S = Finset.Iio b by ext j; simp [S], Fin.card_Iio]
  have hu : 1 ≤ 1+(b.val:ℝ)*r := le_add_of_nonneg_right (by positivity)
  have hprefix := prefix_tenth_moment ν Z hi r K C hr hr' hK hC hCK hm raw S
  rw [hc] at hprefix
  simpa [S,Y,Finset.sum_apply] using expected_blockWeight_sq ν (fun ω => ∑ j ∈ S, (Z j ω:ℝ))
    (1+b.val*r) L hu Integrable.of_finite Integrable.of_finite hprefix

end CliqueSearch
