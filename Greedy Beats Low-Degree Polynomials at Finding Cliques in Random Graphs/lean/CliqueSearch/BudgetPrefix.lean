import CliqueSearch.Centered
import CliqueSearch.BudgetWeight
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Binomial moments of a prefix of independent clique counts. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

theorem choose_moment_of_factorial {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : Ω → ℕ) {L : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ k, k+1 ≤ L → (∫ w, ((Z w).descFactorial (k+1):ℝ) ∂ν) ≤ r*(2*r)^k)
    {j : ℕ} (hj : j ≤ L) :
    (∫ w, ((Z w).choose j:ℝ) ∂ν) ≤ (2*r)^j/j.factorial := by
  cases j with
  | zero => simp
  | succ k =>
    have h := hf k hj
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at h
    rw [integral_const_mul] at h
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (k+1))).mpr
    rw [mul_comm,pow_succ]
    nlinarith [mul_nonneg hr (pow_nonneg (show 0 ≤ 2*r by positivity) k)]

private theorem choose_moment_add {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X Y : Ω → ℕ) (ind : IndepFun X Y ν) (k : ℕ) :
    (∫ w, ((X w+Y w).choose k:ℝ) ∂ν) =
      ∑ i ∈ range (k+1), (∫ w, ((X w).choose i:ℝ) ∂ν)*(∫ w, ((Y w).choose (k-i):ℝ) ∂ν) := by
  simp_rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,Nat.cast_mul]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro i _
  have h := ind.comp (φ:=fun x : ℕ => (x.choose i:ℝ)) (ψ:=fun y : ℕ => (y.choose (k-i):ℝ))
    .of_discrete .of_discrete
  exact h.integral_fun_mul_eq_mul_integral Integrable.of_finite.aestronglyMeasurable
    Integrable.of_finite.aestronglyMeasurable

theorem prefix_choose_moment {Ω ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : ι → Ω → ℕ)
    (hi : iIndepFun Z ν) {L : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i k, k+1 ≤ L → (∫ w, ((Z i w).descFactorial (k+1):ℝ) ∂ν) ≤ r*(2*r)^k)
    (S : Finset ι) (j : ℕ) (hj : j ≤ L) :
    (∫ w, (((∑ i ∈ S, Z i) w).choose j:ℝ) ∂ν) ≤ (2*((S.card:ℝ)*r))^j/j.factorial := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty => cases j <;> simp
  | @insert i S hn ih =>
    let x := 2*r
    let y := 2*((S.card:ℝ)*r)
    have hxx : 0 ≤ x := by dsimp [x]; positivity
    have hyy : 0 ≤ y := by dsimp [y]; positivity
    have ind := (hi.indepFun_finsetSum_of_notMem (fun _ => Measurable.of_discrete) hn).symm
    rw [sum_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    change (∫ w, ((Z i w + (∑ a ∈ S, Z a) w).choose j:ℝ) ∂ν) ≤ _
    rw [choose_moment_add ν _ _ ind,show 2*(((S.card:ℝ)+1)*r) = x+y by dsimp [x,y];ring,
      add_pow,Finset.sum_div]
    apply sum_le_sum
    intro a ha
    have haj := Finset.mem_range_succ_iff.mp ha
    have hX := choose_moment_of_factorial ν (Z i) hr (hf i) (haj.trans hj)
    have hY := ih (j-a) ((Nat.sub_le j a).trans hj)
    have hfac : (j.choose a:ℝ) * (a.factorial:ℝ) * ((j-a).factorial:ℝ) = (j.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial haj
    calc
      _ ≤ (x^a/a.factorial) * (y^(j-a)/(j-a).factorial) :=
        mul_le_mul hX hY (integral_nonneg fun _ => Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp; linear_combination -(x^a*y^(j-a))*hfac

end CliqueSearch
