import CliqueSearch.BudgetEarlyMoment
import CliqueSearch.BudgetScores
import CliqueSearch.BudgetSum
import CliqueSearch.Centered

noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

private theorem sum_budget_weights {B : ℕ} {T e E K r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2)
    (hT : 0 ≤ T) (he : 0 ≤ e) (hE : 0 ≤ E) (hK : 0 ≤ K) (hocc : r-r^2 ≤ 1-e)
    (w : Fin B → ℝ) (early : ∀ b, (b.val:ℝ)*r ≤ T → w b ≤ e^b.val+E)
    (late : ∀ b, T < (b.val:ℝ)*r → w b ≤ K/(1+b.val*r)^2) :
    ∑ b, r*w b ≤ 1+2*r+(T+r)*E+8*K/(1+T) := by
  classical
  let A (i : ℕ) := if (i:ℝ)*r ≤ T then r else 0
  let L (i : ℕ) := if T < (i:ℝ)*r then r/(1+(i:ℝ)*r)^2 else 0
  have per (b : Fin B) : r*w b ≤ r*e^b.val + A b.val*E + K*L b.val := by
    by_cases h : (b.val:ℝ)*r ≤ T
    · simp only [A,L,if_pos h,if_neg (not_lt.mpr h),mul_zero,add_zero]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (early b h) hr.le
    · simp only [A,L,if_neg h,if_pos (lt_of_not_ge h),zero_mul,add_zero]
      have h₁ := mul_le_mul_of_nonneg_left (late b (lt_of_not_ge h)) hr.le
      linarith only [h₁, mul_nonneg hr.le (pow_nonneg he b.val),
        show r*(K/(1+b.val*r)^2)=K*(r/(1+b.val*r)^2) by ring]
  have ha : ∑ b : Fin B, A b.val ≤ T+r := by
    rw [Fin.sum_univ_eq_sum_range A]; exact budget_early_length B hT hr
  have hl : ∑ b : Fin B, L b.val ≤ 8/(1+T) := by
    rw [Fin.sum_univ_eq_sum_range L]; exact budget_late_tail B hT hr.le (by linarith)
  have z := sum_le_sum (s:=univ) (fun b _ => per b)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at z
  rw [← mul_sum]
  linarith only [z,budget_empty_sum B he hr hr' hocc,mul_le_mul_of_nonneg_right ha hE,
    mul_le_mul_of_nonneg_left hl hK,show K*(8/(1+T))=8*K/(1+T) by ring]

/-- The late-block polynomial has uniform inverse-square decay in the prefix mean. -/
private theorem late_decay :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν] {B : ℕ} (Z : Fin B → Ω → ℕ)
      (_hi : iIndepFun Z ν) {r : ℝ} (_hr : 0 ≤ r) (_hr' : r ≤ 1)
      (_hm : ∀ b, (∫ ω, (Z b ω:ℝ) ∂ν) = r)
      (_hf : ∀ b, (∫ ω, ((Z b ω).descFactorial 10:ℝ) ∂ν) ≤ r*(2*r)^9) (b : Fin B),
      (∫ ω, (blockWeight (1+b.val*r) (∑ j ∈ univ.filter (· < b), (Z j ω:ℝ)))^2 ∂ν) ≤ K/(1+b.val*r)^2 := by
  let K := (18:ℝ)^9+2^19
  let C := 1024*(1+K)
  let L := 1024*(1+C^10)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCK : 1024*(1+K) ≤ C^2 := by change C ≤ C^2; nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr hC)]
  refine ⟨4+4*L,by dsimp [L]; positivity,?_⟩
  intro Ω ms fin sing ν pr B Z hi r hr hr' hm hf b
  let S := univ.filter (fun j : Fin B => j < b)
  have hc : S.card = b.val := by rw [show S = Iio b by ext j; simp [S], Fin.card_Iio]
  have raw i : (∫ ω, (Z i ω:ℝ)^10 ∂ν) ≤ K*r := raw_tenth_moment ν (Z i) r hr hr' (hm i) (hf i)
  have h := prefix_tenth_moment ν Z hi r K C hr hr' hK hC hCK hm raw S
  rw [hc] at h
  exact expected_blockWeight_sq ν _ _ L (le_add_of_nonneg_right (by positivity))
    Integrable.of_finite Integrable.of_finite h

/-- Joint expected energy in terms of the common empty-block probability and the
one-block factorial moments. The constant is independent of the interpolation degree. -/
theorem budget_gate :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν] {B d L : ℕ} (Z : Fin B → Ω → ℕ)
      (_hi : iIndepFun Z ν) {T e r : ℝ} (_hT : 0 ≤ T) (_hr : 0 < r) (_hr' : r ≤ 1/2)
      (_he : 0 ≤ e) (_hocc : r-r^2 ≤ 1-e) (_hL : 10 ≤ L) (_hd : 2*d ≤ L)
      (_hm : ∀ b, (∫ ω, (Z b ω:ℝ) ∂ν) = r)
      (_hf : ∀ b k, k+1 ≤ L → (∫ ω, ((Z b ω).descFactorial (k+1):ℝ) ∂ν) ≤ r*(2*r)^k)
      (_hzero : ∀ b, ν.real {ω | (∑ i ∈ univ.filter (· < b), Z i) ω = 0} = e^b.val),
      (∫ ω, ∑ b : Fin B, (Z b ω:ℝ)^2 *
        (budgetWeight d T (b.val*r) (∑ j ∈ univ.filter (· < b), (Z j ω:ℝ)))^2 ∂ν) ≤
        (1+2*r)*(1+2*r+(T+r)*budgetExpTail T d+8*K/(1+T)) := by
  classical
  obtain ⟨K,hK,hdec⟩ := late_decay
  refine ⟨K,hK,?_⟩
  intro Ω ms fin sing ν pr B d L Z hi T e r hT hr hr' he hocc hL hd hm hf hzero
  let Y (b : Fin B) (ω : Ω) := (Z b ω:ℝ)
  let S (b : Fin B) := univ.filter (fun j => j < b)
  let W (b : Fin B) (ω : Ω) := budgetWeight d T (b.val*r) (∑ j ∈ S b, Y j ω)
  let w (b : Fin B) := ∫ ω, (W b ω)^2 ∂ν
  have hY : iIndepFun Y ν := hi.comp (fun _ (z:ℕ) => (z:ℝ)) (fun _ => .of_discrete)
  have hZ (b : Fin B) : (∫ ω, (Y b ω)^2 ∂ν) ≤ (1+2*r)*r := by
    have hz (z : ℕ) : (z:ℝ)^2 = (z:ℝ)+(z.descFactorial 2:ℝ) := by
      cases z <;> simp [Nat.descFactorial]; ring
    simp only [Y,hz]
    rw [integral_add Integrable.of_finite Integrable.of_finite,hm]
    linarith [hf b 1 (by omega)]
  have hw := sum_budget_weights hr hr' hT he (budgetExpTail_nonneg hT d) hK.le hocc w
  have hearly (b : Fin B) (hb : (b.val:ℝ)*r ≤ T) : w b ≤ e^b.val + budgetExpTail T d := by
    have hc : (S b).card = b.val := by rw [show S b = Iio b by ext j; simp [S],Fin.card_Iio]
    have h := early_prefix_second_moment (T:=T) ν Z hi hd hr.le hf (S b) (by simpa only [hc] using hb)
    rw [hzero] at h
    simpa only [w,W,budgetWeight,if_pos hb,Y,Finset.sum_apply,Nat.cast_sum] using h
  have hlate (b : Fin B) (hb : T < (b.val:ℝ)*r) : w b ≤ K/(1+b.val*r)^2 := by
    have h := hdec ν Z hi hr.le (by linarith) hm (fun i => hf i 9 (by omega)) b
    simpa only [w,W,budgetWeight,if_neg (not_le.mpr hb),Y,S] using h
  have hsum := hw hearly hlate
  change (∫ ω, ∑ b : Fin B, (Y b ω)^2 * (W b ω)^2 ∂ν) ≤ _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ ≤ ∑ b : Fin B, ((1+2*r)*r)*(w b) := by
      apply sum_le_sum
      intro b _
      have pind := (hY.indepFun_finsetSum_of_notMem (fun _ => Measurable.of_discrete)
        (show b ∉ S b by simp [S])).symm
      have hind := pind.comp (φ := fun z : ℝ => z^2) (ψ := fun z : ℝ => (budgetWeight d T (b.val*r) z)^2)
        (by fun_prop) (by unfold budgetWeight; split_ifs
                          · unfold earlyWeight; fun_prop
                          · unfold blockWeight; fun_prop)
      have heq := hind.integral_fun_mul_eq_mul_integral (μ:=ν)
        (AEStronglyMeasurable.of_discrete) (AEStronglyMeasurable.of_discrete)
      simp only [Function.comp_def,Finset.sum_apply] at heq
      change (∫ ω, (Y b ω)^2 * (W b ω)^2 ∂ν) = (∫ ω, (Y b ω)^2 ∂ν) * w b at heq
      rw [heq]
      exact mul_le_mul_of_nonneg_right (hZ b) (integral_nonneg fun _ => sq_nonneg _)
    _ = (1+2*r)*(∑ b, r*w b) := by simp only [mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by linarith)

end CliqueSearch
