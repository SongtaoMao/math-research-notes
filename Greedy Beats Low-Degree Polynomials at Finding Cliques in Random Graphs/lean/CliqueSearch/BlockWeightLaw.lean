import CliqueSearch.GateMoments
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
theorem prefix_tenth_moment_lp {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : ι → Ω → ℕ) (hi : iIndepFun Z ν)
    (hmZ : ∀ i, Measurable (Z i)) (hZ : ∀ i, MemLp (fun w => (Z i w : ℝ)) 10 ν)
    (r K C : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hCK : 1024*(1+K) ≤ C^2)
    (hmean : ∀ i, (∫ ω, (Z i ω : ℝ) ∂ν) = r)
    (hraw : ∀ i, (∫ ω, (Z i ω : ℝ)^10 ∂ν) ≤ K*r) (S : Finset ι) :
    (∫ ω, (1+S.card*r-∑ i ∈ S, (Z i ω : ℝ))^10 ∂ν) ≤
      (1024*(1+C^10)) * (1+S.card*r)^5 := by
  classical
  let X := fun i ω => (Z i ω:ℝ)-r
  have mX (i) : Measurable (X i) := ((Measurable.of_discrete (f := fun z : ℕ => (z:ℝ))).comp (hmZ i)).sub measurable_const
  have lp (i) : MemLp (X i) 10 ν := (hZ i).sub (memLp_const r)
  have ind : iIndepFun X ν := hi.comp (fun _ (z:ℕ) => (z:ℝ)-r) (fun _ => .of_discrete)
  have means (i) : (∫ ω, X i ω ∂ν) = 0 := by
    dsimp [X]
    rw [integral_sub ((hZ i).integrable (by norm_num)) (integrable_const _), hmean]; simp
  have centered (i k) (hk : 2 ≤ k) (h10 : k ≤ 10) :
      |∫ ω, (X i ω)^k ∂ν| ≤ (1+K)*r := by
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ ω, r+(Z i ω:ℝ)^10 ∂ν := integral_mono (integrable_pow_of_memLp_ten ν (lp i) h10).abs
        ((integrable_const r).add (integrable_pow_of_memLp_ten ν (hZ i) le_rfl))
        (fun ω => centered_count_power _ _ r hr hr' (by omega) h10)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (integrable_pow_of_memLp_ten ν (hZ i) (le_refl 10)), integral_const, probReal_univ, one_smul]
        linarith [hraw i]
  let Y := ∑ i ∈ S, X i
  have lpY : MemLp Y 10 ν := memLp_finsetSum' S (fun j _ => lp j)
  have hY := integrable_pow_of_memLp_ten ν lpY (le_refl 10)
  have h1Y := integrable_pow_of_memLp_ten ν ((memLp_const (1:ℝ)).sub lpY) (le_refl 10)
  have M := independent_centered_moments_lp ν X ind mX lp r (1+K) C hr (by linarith) hC hCK means centered S 10 le_rfl
  change |∫ ω, (Y ω)^10 ∂ν| ≤ C^10*(1+S.card*r)^5 at M
  have eq (ω) : 1+S.card*r-∑ i ∈ S, (Z i ω:ℝ) = 1-Y ω := by
    simp [Y,X,Finset.sum_sub_distrib]; ring
  simp_rw [eq]
  calc
    _ ≤ ∫ ω, 1024*(1+(Y ω)^10) ∂ν := integral_mono h1Y (((integrable_const (1:ℝ)).add hY).const_mul 1024)
      (fun ω => shifted_tenth _)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hY,
        integral_const, probReal_univ, one_smul]
      have hu : (1:ℝ) ≤ (1+S.card*r)^5 := one_le_pow₀
        (show (1:ℝ) ≤ 1+S.card*r from le_add_of_nonneg_right (by positivity))
      nlinarith [(le_abs_self _).trans M]

/-- The block gate for arbitrary independent, integer-valued counts with the
given common mean and tenth-moment bound on any probability space. -/
theorem block_weight_estimates (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {B : ℕ} (Z : Fin B → Ω → ℕ) (r : ℝ), 0 < r → r ≤ 1 →
    (∀ i, Measurable (Z i)) → iIndepFun Z ν →
    (∀ i, MemLp (fun w => (Z i w:ℝ)) 10 ν) →
    (∀ i, (∫ w, (Z i w:ℝ) ∂ν) = r) → (∀ i, (∫ w, (Z i w:ℝ)^10 ∂ν) ≤ K*r) →
    let W := fun (b : Fin B) w => blockWeight (1+b.val*r)
      (∑ j ∈ Finset.Iio b, (Z j w:ℝ))
    (∀ b, (∫ w, (W b w)^2 ∂ν) ≤ C/(1+b.val*r)^2) ∧
    (∑ b, r*(∫ w, (W b w)^2 ∂ν)) ≤ 2*C := by
  let A := 1024*(1+K)
  let L := 1024*(1+A^10)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 < 4+4*L := by positivity
  refine ⟨4+4*L,hC,?_⟩
  intro Ω _ ν _ B Z r hr hr' hm hi lp hmean hraw W
  have per (b : Fin B) : (∫ w, (W b w)^2 ∂ν) ≤ (4+4*L)/(1+b.val*r)^2 := by
    let T := fun w => ∑ j ∈ Finset.Iio b, (Z j w:ℝ)
    let u := 1+(b.val:ℝ)*r
    have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
    have hlpT : MemLp T 10 ν := memLp_finsetSum _ (fun j _ => lp j)
    have hcent := integrable_pow_of_memLp_ten ν ((memLp_const u).sub hlpT) (le_refl 10)
    have hW : Integrable (fun w => (W b w)^2) ν := by
      have hlp := (integrable_const (4/u^2)).add (hcent.const_mul (4/u^7))
      have hmt : Measurable T := Finset.measurable_fun_sum _ fun j _ =>
        (Measurable.of_discrete (f := fun z : ℕ => (z:ℝ))).comp (hm _)
      have hmw : Measurable (fun w => (W b w)^2) := by
        change Measurable (fun w => (blockWeight u (T w))^2)
        unfold blockWeight; fun_prop
      apply hlp.mono' hmw.aestronglyMeasurable
      filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa [W,T,u,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using blockWeight_sq u (T w) hu
    apply expected_blockWeight_sq ν T u L hu hW hcent
    have hCK : 1024*(1+K) ≤ A^2 := by change A ≤ A^2; nlinarith [sq_nonneg (A-1)]
    simpa [u,T,L,Fin.card_Iio] using
      prefix_tenth_moment_lp ν Z hi hm lp r K A hr.le hr' hK hA hCK hmean hraw (Finset.Iio b)
  refine ⟨per,?_⟩
  calc
    _ ≤ ∑ b : Fin B, r*((4+4*L)/(1+b.val*r)^2) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (per b) hr.le)
    _ = (4+4*L)*∑ j ∈ Finset.range B, r/(1+(j:ℝ)*r)^2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => r/(1+(j:ℝ)*r)^2),Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left (sum_block_weights B hr.le hr') hC.le

/-- The gate accepts an empty prefix and has no positive score after the first hit. -/
theorem blockWeight_sign (u : ℝ) (z : ℕ) :
    blockWeight u 0 = 1 ∧ (0 < z → blockWeight u z ≤ 0) := by
  refine ⟨by simp [blockWeight],?_⟩
  intro hz
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (by positivity : 0 ≤ (1-(z:ℝ)/u)^4)

end CliqueSearch
