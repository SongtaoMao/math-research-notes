import CliqueSearch.BudgetPrefix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals

/-! The second moment of the early-block weight and the vanishing error term. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology

def budgetExpTail (T : ℝ) (d : ℕ) := ∑ j ∈ Icc d (2*d), (8*T)^j/j.factorial

theorem budgetExpTail_nonneg {T : ℝ} (hT : 0 ≤ T) (d : ℕ) : 0 ≤ budgetExpTail T d :=
  sum_nonneg fun _ _ => by positivity

theorem budgetExpTail_tendsto (T : ℝ) : Tendsto (budgetExpTail T) atTop (𝓝 0) := by
  let f := fun (j : ℕ) => (8*T)^j/j.factorial
  have h := (Real.summable_pow_div_factorial (8*T)).hasSum.tendsto_sum_nat
  have ha : Tendsto (fun d : ℕ => 2*d+1) atTop atTop :=
    tendsto_atTop_mono (fun d => (show d ≤ 2*d+1 by omega)) tendsto_id
  have hh := (h.comp ha).sub h
  have eq (d : ℕ) : budgetExpTail T d = (∑ j ∈ range (2*d+1), f j) - ∑ j ∈ range d, f j := by
    unfold budgetExpTail
    rw [← Finset.sum_Ico_eq_sub f (by omega : d ≤ 2*d+1)]
    have hi : Icc d (2*d) = Ico d (2*d+1) := by ext j; simp only [mem_Icc,mem_Ico]; omega
    rw [hi]
  simpa [funext eq, f, Function.comp_def] using hh

theorem early_weight_second_moment {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : Ω → ℕ)
    {d : ℕ} {T : ℝ} (hZ : ∀ j ∈ Icc d (2*d),
      (∫ w, ((Z w).choose j:ℝ) ∂ν) ≤ (2*T)^j/j.factorial) :
    (∫ w, (earlyWeight d (Z w))^2 ∂ν) ≤ ν.real {w | Z w = 0}+budgetExpTail T d := by
  classical
  let E := {w | Z w = 0}
  let P := fun w => ∑ j ∈ Icc d (2*d), (4:ℝ)^j*((Z w).choose j:ℝ)
  have bound (w) : (earlyWeight d (Z w))^2 ≤
      E.indicator (fun _ => (1:ℝ)) w + P w := by
    cases h : Z w with
    | zero =>
      rw [Set.indicator_of_mem (show w ∈ E from h)]
      have hp : 0 ≤ P w := sum_nonneg fun _ _ => by positivity
      simp [hp]
    | succ z =>
      rw [Set.indicator_of_notMem (show w ∉ E from by simp [E,h]),zero_add,earlyWeight_nat_succ,mul_pow]
      have hone : ((-1:ℝ)^d)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [hone,one_mul]
      dsimp only [P]
      exact_mod_cast (choose_sq_le_union_count z d).trans (sum_le_sum (s:=Icc d (2*d))
        (fun j _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega : z ≤ Z w))))
  have h := integral_mono (μ:=ν) Integrable.of_finite Integrable.of_finite bound
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator (MeasurableSet.of_discrete (s:=E)), integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at h
  apply h.trans
  apply add_le_add_right
  dsimp [P, budgetExpTail]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_le_sum
  intro j hj
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hZ j hj) (by positivity : (0:ℝ) ≤ 4^j)).trans_eq ?_
  rw [← mul_div_assoc,← mul_pow]
  ring_nf

theorem early_prefix_second_moment {Ω ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : ι → Ω → ℕ)
    (hi : iIndepFun Z ν) {d L : ℕ} (hd : 2*d ≤ L) {r T : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i k, k+1 ≤ L → (∫ w, ((Z i w).descFactorial (k+1):ℝ) ∂ν) ≤ r*(2*r)^k)
    (S : Finset ι) (hT : (S.card:ℝ)*r ≤ T) :
    (∫ w, (earlyWeight d (((∑ i ∈ S, Z i) w):ℝ))^2 ∂ν) ≤
      ν.real {w | (∑ i ∈ S, Z i) w = 0}+budgetExpTail T d := by
  apply early_weight_second_moment
  intro j hj
  apply (prefix_choose_moment ν Z hi hr hf S j ((mem_Icc.mp hj).2.trans hd)).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hT (by norm_num)) _) (Nat.cast_nonneg _)

end CliqueSearch
