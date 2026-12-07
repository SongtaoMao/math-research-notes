import CliqueSearch.HypergraphTail
import Mathlib.Analysis.MeanInequalitiesPow

/-! Simplifying the fixed-seed estimate to the degree and norm factors in
the ordinary uniform hypergraph lower bound. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube
open scoped BigOperators

/-- On success at least s coordinates contribute one to the squared norm. -/
theorem uniform_size_le_energy {V : Type*} [Fintype V] (r s : ℕ) (p : unitInterval)
    (f : V → (UniformEdge V r → Bool) → ℝ) :
    (s:ℝ)*(edgeLaw (UniformEdge V r) p).real (uniformSuccess r s f) ≤
      ∑ i, ∫ g, f i g^2 ∂edgeLaw (UniformEdge V r) p := by
  classical
  let μ := edgeLaw (UniformEdge V r) p
  let A := uniformSuccess r s f
  have point (g) : A.indicator (fun _ => (s:ℝ)) g ≤ ∑ i, f i g^2 := by
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg]
      obtain ⟨S,hS,_,hf⟩ := hg
      calc
        _ = ∑ _i ∈ S, (1:ℝ) := by simp [hS]
        _ ≤ ∑ i ∈ S, f i g^2 := Finset.sum_le_sum fun i hi => one_le_pow₀ (hf i hi)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg _)
    · rw [Set.indicator_of_notMem hg]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite point
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_comm,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at h
  exact h

private theorem log_budget (A W : ℝ) (D : ℕ) (hA : 1 ≤ A) (hW : 0 ≤ W) :
    Real.log (2+A^D*W*(1+W)) ≤ (D:ℝ)*Real.log A+2*Real.log (2+W) := by
  have hd : 1 ≤ A^D := one_le_pow₀ hA
  have hi : 2 + A^D*W*(1+W) ≤ A^D*(2+W)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) hW]
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hh := Real.log_le_log (show 0 < 2+A^D*W*(1+W) by positivity) hi
  rwa [Real.log_mul (pow_ne_zero _ hpos.ne') (by positivity),Real.log_pow,Real.log_pow] at hh

/-- Interpolation between the number of high scores and its energy. -/
theorem interpolate_degree_norm (r : ℕ) (hr : 2 ≤ r) (D W : ℝ) (hD : 0 ≤ D)
    (hW : 0 ≤ W) :
    min W (D^(((r-1:ℕ):ℝ)⁻¹)) ≤ (D*W)^((r:ℝ)⁻¹) := by
  let x := D^(((r-1:ℕ):ℝ)⁻¹)
  have hx : 0 ≤ x := Real.rpow_nonneg hD _
  have hxpow : x^(r-1) = D := Real.rpow_inv_natCast_pow hD (by omega)
  have hz : 0 ≤ min W x := le_min hW hx
  have hpow : (min W x)^r ≤ D*W := by
    calc
      _ = (min W x)^(r-1)*(min W x) := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ ≤ x^(r-1)*W := mul_le_mul (pow_le_pow_left₀ hz (min_le_right ..) _)
          (min_le_left ..) hz (pow_nonneg hx _)
      _ = _ := by rw [hxpow]
  simpa [Real.pow_rpow_inv_natCast hz (by omega : r ≠ 0)] using
    Real.rpow_le_rpow (pow_nonneg hz _) hpow (inv_nonneg.mpr (Nat.cast_nonneg r))

/-- Combine the logarithmic label bound and the norm bound. Both hypergraph
models use the same interpolation, with different constants in the two cases. -/
theorem simplify_label_estimate (r : ℕ) (hr : 2 ≤ r) (A a M : ℝ)
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hM : 0 ≤ M) :
    let β := ((r-1:ℕ):ℝ)⁻¹
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ℕ) (W u : ℝ), 0 ≤ W → u ≤ W →
      u ≤ M+2*(a*(1+Real.log (2+A^D*W*(1+W))))^β →
      u ≤ K*(1+(Real.log (2+W))^β+((D:ℝ)*W)^((r:ℝ)⁻¹)) := by
  intro β
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hb' : β ≤ 1 := by
    apply (inv_le_one₀ (by exact_mod_cast (show 0 < r-1 by omega))).mpr
    exact_mod_cast (show 1 ≤ r-1 by omega)
  let K := 1+M+2*a^β*(1+(Real.log A)^β+(2:ℝ)^β)
  have hlA := Real.log_nonneg hA
  have hbase : 0 ≤ a^β := Real.rpow_nonneg ha _
  have hla : 0 ≤ (Real.log A)^β := Real.rpow_nonneg hlA _
  have htwo : 0 ≤ (2:ℝ)^β := Real.rpow_nonneg (by norm_num) _
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg (show 0 ≤ 2*a^β by positivity) (show 0 ≤ 1+(Real.log A)^β+(2:ℝ)^β by positivity), hM]
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro D W u hW hE hU
  let L := Real.log (2+W)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have h1 := log_budget A W D hA hW
  have ht : (1+Real.log (2+A^D*W*(1+W)))^β ≤
      1+(Real.log A)^β*(D:ℝ)^β+(2:ℝ)^β*L^β := by
    have hg := Real.log_nonneg (show 1 ≤ 2+A^D*W*(1+W) by
      have := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA) D) hW) (show 0 ≤ 1+W by linarith)
      linarith)
    apply (Real.rpow_le_rpow (by linarith : 0 ≤ 1+Real.log (2+A^D*W*(1+W)))
      (show 1+Real.log (2+A^D*W*(1+W)) ≤ (1+(D:ℝ)*Real.log A)+2*L by dsimp [L]; linarith) hb).trans
    have h₂ := Real.rpow_add_le_add_rpow (show 0 ≤ 1+(D:ℝ)*Real.log A by positivity)
      (show 0 ≤ 2*L by positivity) hb hb'
    have h₃ := Real.rpow_add_le_add_rpow (show (0:ℝ) ≤ 1 by norm_num)
      (mul_nonneg hD hlA) hb hb'
    rw [Real.one_rpow,Real.mul_rpow hD hlA] at h₃
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL] at h₂
    linarith
  have hg : 0 ≤ 1+Real.log (2+A^D*W*(1+W)) := by
    have := Real.log_nonneg (show 1 ≤ 2+A^D*W*(1+W) by
      have := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA) D) hW) (show 0 ≤ 1+W by linarith)
      linarith)
    linarith
  rw [Real.mul_rpow ha hg] at hU
  have hLd : 0 ≤ L^β := Real.rpow_nonneg hL _
  have hDd : 0 ≤ (D:ℝ)^β := Real.rpow_nonneg hD _
  have hU' : u ≤ K*(1+L^β+(D:ℝ)^β) := by
    have hpos : 0 ≤ 2*a^β := by positivity
    have hcL : 2*a^β*(2:ℝ)^β ≤ K := by dsimp [K]; nlinarith [mul_nonneg hbase hla, hM]
    have hcD : 2*a^β*(Real.log A)^β ≤ K := by dsimp [K]; nlinarith [mul_nonneg hbase htwo,hM]
    have hc : M+2*a^β ≤ K := by dsimp [K]; nlinarith [mul_nonneg hbase hla,mul_nonneg hbase htwo]
    nlinarith only [hU, mul_le_mul_of_nonneg_left ht hpos,hc,
      mul_le_mul_of_nonneg_right hcL hLd,mul_le_mul_of_nonneg_right hcD hDd]
  have hm : u ≤ K*(1+L^β+min W ((D:ℝ)^β)) := by
    rcases le_total W ((D:ℝ)^β) with le | le
    · rw [min_eq_left le]
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) hW,mul_nonneg (zero_le_one.trans hK) hLd]
    · rwa [min_eq_right le]
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (interpolate_degree_norm r hr D W hD hW) _) (zero_le_one.trans hK))

/-- The paper's finite quantitative lower estimate for every deterministic
polynomial score family in the ordinary uniform hypergraph. -/
theorem uniform_fixed_degree_bound (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] (s D : ℕ)
      (P : V → MvPolynomial (UniformEdge V r) ℝ) (_hd : ∀ i, (P i).totalDegree ≤ D),
      let f := fun i (g : UniformEdge V r → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P i)
      let W := ∑ i, ∫ g, f i g ^ 2 ∂edgeLaw (UniformEdge V r) p
      (s:ℝ)*(edgeLaw (UniformEdge V r) p).real (uniformSuccess r s f) ≤
        K*(1+(Real.log (2+W))^(((r-1:ℕ):ℝ)⁻¹)+((D:ℝ)*W)^((r:ℝ)⁻¹)) := by
  classical
  let β := ((r-1:ℕ):ℝ)⁻¹
  let a := (2:ℝ)^r*r.factorial/(-Real.log (1-(p:ℝ)))
  let A := (noiseRadius p)⁻¹^4
  have ha : 0 ≤ a := div_nonneg (by positivity) (neg_nonneg.mpr
    (Real.log_neg (sub_pos.mpr hp') (by linarith : 1-(p:ℝ)<1)).le)
  have hA : 1 ≤ A := one_le_pow₀ ((one_le_inv₀ (noiseRadius_pos hp hp')).mpr
    (noiseRadius_lt_one hp hp').le)
  obtain ⟨K,hK,combine⟩ := simplify_label_estimate r hr A a (4+4*r) hA ha (by positivity)
  refine ⟨K,hK,?_⟩
  intro V _ s D P hd f W
  apply combine D W _ (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
    (uniform_size_le_energy r s p f)
  have h := uniform_success_size r s D hr p hp hp' P hd
  exact h.trans_eq (by change 4+2*(2*(r:ℝ)+(a*(1+Real.log (2+A^D*W*(1+W))))^β) = _; ring)
end CliqueSearch.Hypergraph
