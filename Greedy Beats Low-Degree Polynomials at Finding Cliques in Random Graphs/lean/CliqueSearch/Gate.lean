import CliqueSearch.Upper
import Mathlib.Probability.Independence.Integration

/-! Norm estimates for the polynomial weight on each block. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory MvPolynomial
open scoped BigOperators

def blockWeight (u T : ℝ) : ℝ := (1-T) * (1-T/u)^4

theorem eval_weightPoly {E : Type*} (x : E → ℝ) (T : MvPolynomial E ℝ) (μ : ℝ) :
    eval x (weightPoly T μ) = blockWeight (1+μ) (eval x T) := by
  simp [weightPoly, blockWeight, div_eq_inv_mul]

/-- Squared norm of the actual polynomial score is bounded by the block
    counts squared times their respective weights squared. -/
theorem blockScore_energy_le {n B s : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (r : ℝ) (G : Graph n)
    (hs : ∀ b S, S ∈ A b → S.card = s) :
    energy (blockScore A owner r G) ≤ s * ∑ b : Fin B, ((counted G (A b)).card : ℝ)^2 *
      (blockWeight (1+b.val*r) (eval (edgeValue G) (prefixPoly A b)))^2 := by
  classical
  let W := fun b : Fin B => blockWeight (1+b.val*r) (eval (edgeValue G) (prefixPoly A b))
  let U := fun b (v : Fin n) => (((counted G (A b)).filter (v ∈ ·)).card : ℝ)
  have hscore (v : Fin n) : blockScore A owner r G v = U (owner v) v * W (owner v) := by
    simp [U, W, blockScore, scorePoly, eval_weightPoly, eval_countPoly, counted,
      Finset.filter_filter, and_comm]
  have hu (b) : ∑ v : Fin n, (U b v)^2 ≤ s*((counted G (A b)).card : ℝ)^2 :=
    vertex_count_energy _ (fun S h => hs b S (Finset.mem_filter.mp h).1)
  calc
    _ = ∑ v : Fin n, (U (owner v) v)^2*(W (owner v))^2 := by simp [energy, hscore, mul_pow]
    _ ≤ ∑ v : Fin n, ∑ b : Fin B, (U b v)^2*(W b)^2 := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
        mul_nonneg (sq_nonneg (U b v)) (sq_nonneg (W b))) (Finset.mem_univ (owner v))
    _ = ∑ b : Fin B, (∑ v : Fin n, (U b v)^2)*(W b)^2 := by
      rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ b : Fin B, (s*((counted G (A b)).card : ℝ)^2)*(W b)^2 :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hu b) (sq_nonneg _))
    _ = _ := by simp [W, Finset.mul_sum, mul_assoc]

/-- When the squared fluctuation exceeds u, charge its eighth power to its
    tenth power. Below u, the weight squared is already at most 4/u². -/
theorem blockWeight_sq (u T : ℝ) (hu : 1 ≤ u) :
    (blockWeight u T)^2 ≤ 4/u^2 + 4*(u-T)^10/u^7 := by
  have up : 0 < u := by linarith
  let y := u-T
  have hsq : (1-T)^2 ≤ 2*(u^2+y^2) := by
    have h₁ : (1-T)^2 ≤ 2*((1-u)^2 + y^2) := by
      dsimp [y]; nlinarith [sq_nonneg ((1-u)-(u-T))]
    have h₂ : (1-u)^2 ≤ u^2 := by nlinarith
    linarith
  have hw : (blockWeight u T)^2 = (1-T)^2*y^8/u^8 := by
    unfold blockWeight y
    field_simp
  rw [hw]
  change _ ≤ 4/u^2 + 4*y^10/u^7
  apply (div_le_iff₀ (pow_pos up 8)).mpr
  have hr : (4/u^2+4*y^10/u^7)*u^8 = 4*u^6+4*u*y^10 := by
    field_simp
  rw [hr]
  have hmain := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ y^8)
  by_cases h : y^2 ≤ u
  · have h8 : y^8 ≤ u^4 := by simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg y) h 4
    have h2 : (1-T)^2 ≤ 4*u^2 := by nlinarith [mul_nonneg up.le (sub_nonneg.mpr hu)]
    have hc := mul_le_mul h2 h8 (by positivity : 0 ≤ y^8) (by positivity : 0 ≤ 4*u^2)
    nlinarith [mul_nonneg up.le (by positivity : 0 ≤ y^10)]
  · have h10 := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity : 0 ≤ y^8)
    have hut := mul_le_mul_of_nonneg_left h10 up.le
    have hyu := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ y^10)
    nlinarith [show 0 ≤ u^6 by positivity]

/-- The gate estimate reduces to the centered tenth moment for the independent
    sum T. All expectations here use the original probability measure. -/
theorem expected_blockWeight_sq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (T : Ω → ℝ) (u K : ℝ) (hu : 1 ≤ u)
    (hw : Integrable (fun ω => (blockWeight u (T ω))^2) ν)
    (hm : Integrable (fun ω => (u - T ω)^10) ν)
    (h10 : (∫ ω, (u-T ω)^10 ∂ν) ≤ K*u^5) :
    (∫ ω, (blockWeight u (T ω))^2 ∂ν) ≤ (4+4*K)/u^2 := by
  have up : 0 < u := by linarith
  let v : Ω → ℝ := fun ω => (u-T ω)^10
  have hv : Integrable v ν := hm
  have hmul : Integrable (fun ω => (4/u^7)*v ω) ν := hv.const_mul _
  have h := integral_mono hw ((integrable_const (4/u^2)).add hmul) (fun ω => by
    simpa [v, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using blockWeight_sq u (T ω) hu)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hmul, integral_const_mul, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  have hb := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 4/u^7)
  have heq : 4/u^2+(4/u^7)*(K*u^5) = (4+4*K)/u^2 := by field_simp
  rw [← heq]
  exact h.trans (add_le_add_right hb _)

/-- Telescope the sum over block indices, uniformly in the number of blocks. -/
theorem sum_block_weights (B : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ j ∈ Finset.range B, r/(1+(j:ℝ)*r)^2 ≤ 2 := by
  let g := fun j : ℕ => 1/(1+(j:ℝ)*r)
  have hstep (j : ℕ) : r/(1+(j:ℝ)*r)^2 ≤ 2*(g j-g (j+1)) := by
    let u := 1+(j:ℝ)*r
    have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
    have hp : 0 < u := by linarith
    have hp' : 0 < u+r := by linarith
    change r/u^2 ≤ 2*(1/u-1/(1+((j+1:ℕ):ℝ)*r))
    rw [show 1+((j+1:ℕ):ℝ)*r = u+r by dsimp [u]; push_cast; ring]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hr hp.le) (show 0 ≤ u-r by linarith)]
  have h := Finset.sum_le_sum (s := Finset.range B) (fun i _ => hstep i)
  rw [← Finset.mul_sum, Finset.sum_range_sub'] at h
  apply h.trans
  have hn : 0 ≤ g B := by dsimp [g]; positivity
  rw [show g 0 = 1 by simp [g]]
  linarith

/-- The current block count is independent of the weight determined by earlier
    counts. Summing their expected products gives a uniform energy bound. -/
theorem independent_block_energy {Ω : Type*} [MeasurableSpace Ω] {B : ℕ}
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : Fin B → Ω → ℝ)
    (hm : ∀ b, Measurable (Z b)) (hi : ProbabilityTheory.iIndepFun Z ν)
    (r L K : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hZ : ∀ b, Integrable (fun ω => (Z b ω)^2) ν)
    (hz : ∀ b, (∫ ω, (Z b ω)^2 ∂ν) ≤ L*r) :
    let W := fun b : Fin B => fun ω => blockWeight (1+b.val*r)
      ((∑ j ∈ Finset.univ.filter (· < b), Z j) ω)
    (∀ b, Integrable (fun ω => (W b ω)^2) ν) →
    (∀ b, (∫ ω, (W b ω)^2 ∂ν) ≤ K/(1+b.val*r)^2) →
    (∫ ω, ∑ b : Fin B, (Z b ω)^2*(W b ω)^2 ∂ν) ≤ 2*L*K := by
  intro W hW hw
  have hind (b : Fin B) : ProbabilityTheory.IndepFun (fun ω => (Z b ω)^2) (fun ω => (W b ω)^2) ν := by
    have hp := (hi.indepFun_finsetSum_of_notMem hm
      (show b ∉ Finset.univ.filter (· < b) by simp)).symm
    exact hp.comp (φ := fun z : ℝ => z^2)
      (ψ := fun t : ℝ => (blockWeight (1+b.val*r) t)^2) (by fun_prop) (by unfold blockWeight; fun_prop)
  rw [integral_finsetSum Finset.univ (f := fun b ω => (Z b ω)^2*(W b ω)^2)
    (fun b _ => (hind b).integrable_mul (hZ b) (hW b))]
  calc
    _ ≤ ∑ b : Fin B, (L*K)*(r/(1+b.val*r)^2) := by
      apply Finset.sum_le_sum
      intro b _
      rw [(hind b).integral_fun_mul_eq_mul_integral (hZ b).aestronglyMeasurable (hW b).aestronglyMeasurable]
      calc
        _ ≤ (L*r)*(K/(1+b.val*r)^2) := mul_le_mul (hz b) (hw b)
          (integral_nonneg (fun _ => sq_nonneg _)) (mul_nonneg hL hr)
        _ = _ := by ring
    _ = (L*K)*∑ j ∈ Finset.range B, r/(1+(j:ℝ)*r)^2 := by 
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => r/(1+(j:ℝ)*r)^2)]
    _ ≤ _ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (sum_block_weights B hr hr') (mul_nonneg hL hK)

end CliqueSearch
