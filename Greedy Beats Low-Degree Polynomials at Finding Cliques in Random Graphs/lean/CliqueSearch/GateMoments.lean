import CliqueSearch.Centered
/-! The moment estimate for independent counts with an integrable tenth power,
on an arbitrary probability space. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem integrable_pow_of_memLp_ten {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {X : Ω → ℝ} (h : MemLp X 10 ν) {k : ℕ} (hk : k ≤ 10) :
    Integrable (fun w => (X w)^k) ν := by
  apply (integrable_norm_iff ((continuous_id.pow k).comp_aestronglyMeasurable h.aestronglyMeasurable)).mp
  have hl : MemLp X (k:ℝ≥0∞) ν := h.mono_exponent (by exact_mod_cast hk)
  simpa [Real.norm_eq_abs,abs_pow] using hl.integrable_norm_pow'

private theorem moment_add_lp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X Y : Ω → ℝ) (hi : IndepFun X Y ν) (hx : MemLp X 10 ν)
    (hy : MemLp Y 10 ν) (k : ℕ) (hk : k ≤ 10) :
    (∫ w, (X w+Y w)^k ∂ν) =
    ∑ i ∈ Finset.range (k+1), (∫ w, (X w)^i ∂ν)*(∫ w, (Y w)^(k-i) ∂ν)*k.choose i := by
  have ind (i) := hi.comp (φ:=fun x : ℝ => x^i) (ψ:=fun y : ℝ => y^(k-i)) (by fun_prop) (by fun_prop)
  have H (i) (h : i ∈ Finset.range (k+1)) :=
    ((ind i).integrable_mul (integrable_pow_of_memLp_ten ν hx ((Finset.mem_range_succ_iff.mp h).trans hk))
      (integrable_pow_of_memLp_ten ν hy ((Nat.sub_le k i).trans hk))).mul_const (k.choose i:ℝ)
  simp only [Pi.mul_apply,Function.comp_apply] at H
  simp_rw [add_pow]
  rw [integral_finsetSum _ H]
  apply Finset.sum_congr rfl
  intro i h
  rw [integral_mul_const]
  congr 1
  exact (ind i).integral_fun_mul_eq_mul_integral ((continuous_id.pow i).comp_aestronglyMeasurable hx.aestronglyMeasurable)
    ((continuous_id.pow _).comp_aestronglyMeasurable hy.aestronglyMeasurable)

theorem independent_centered_moments_lp {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : ι → Ω → ℝ) (hi : iIndepFun X ν)
    (mX : ∀ i, Measurable (X i)) (lp : ∀ i, MemLp (X i) 10 ν)
    (r K C : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K) (hC : 1 ≤ C) (hCK : 1024*K ≤ C^2)
    (hmean : ∀ i, ∫ ω, X i ω ∂ν = 0)
    (hm : ∀ i k, 2 ≤ k → k ≤ 10 → |∫ ω, (X i ω)^k ∂ν| ≤ K*r)
    (S : Finset ι) (k : ℕ) (hk : k ≤ 10) :
    |∫ ω, ((∑ i ∈ S, X i) ω)^k ∂ν| ≤ C^k * (1+S.card*r)^(k/2) := by
  classical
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
      rw [integral_finsetSum (insert i S) (f := X) (fun j _ => (lp j).integrable (by norm_num))]
      simp [hmean, hC₀]
    · let j := k+2
      have ind := (hi.indepFun_finsetSum_of_notMem mX hnot).symm
      have binom := moment_add_lp ν (X i) (∑ a ∈ S, X a) ind (lp i)
        (memLp_finsetSum' S (fun a _ => lp a)) j hk
      rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      change |∫ ω, (X i ω + (∑ a ∈ S, X a) ω)^j ∂ν| ≤ C^j*(1+((S.card:ℝ)+1)*r)^(j/2)
      rw [binom, show 1+((S.card:ℝ)+1)*r = (1+S.card*r)+r by ring]
      exact moment_step _ _ j (by dsimp [j]; omega) hk r K C _ hr hK hC hCK hu (by simp)
        (by simpa using hmean i) (fun a ha ha' => hm i a ha (ha'.trans hk)) (fun a ha => ih a (ha.trans hk))


end CliqueSearch
