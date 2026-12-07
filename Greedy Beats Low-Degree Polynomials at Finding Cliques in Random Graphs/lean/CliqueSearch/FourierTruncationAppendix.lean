import CliqueSearch.FourierTruncationConstruction
import CliqueSearch.UpperParameters

namespace CliqueSearch.FourierTruncation
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The fixed-confidence appendix, with explicit errors vanishing under
s → ∞ and an arbitrary fixed gap below 2 log₂ n. -/
theorem eventual_fixed_scores (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 2)
    (hsl : ∀ᶠ n : ℕ in atTop, (s n:ℝ) ≤ (2-ε)*Real.logb 2 n) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Score n,
      HasDegree (cutoffDegree ((s n).choose 2) (s n)) f ∧
      (∫ G, energy (f G) ∂law n) ≤ (8/9 + (1/Real.log n)^2)*(s n:ℝ) ∧
      1/4-(1/Real.log n)^2-16/(s n:ℝ) ≤ (law n).real (exactEvent f (s n)) := by
  classical
  have pars := eventual_block_parameters (p := (1/2:ℝ)) (by norm_num) (by norm_num)
    he he' s hs (by norm_num at *; exact hsl)
  filter_upwards [pars,hs.eventually_ge_atTop 2] with n hn hs2
  obtain ⟨B,m,q,hB,hBm,hs1,hsm,hlog,hlog1,hBlog,hq,hqb,hqm⟩ := hn
  let l := 1/Real.log (n:ℝ)
  let t := (s n).choose 2
  let M := 2^(t-1)
  let a := (1/2:ℝ)^t
  have ht : 0<t := Nat.choose_pos hs2
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : 0 < (B:ℝ) := by linarith
  have hqp : 0 < q := by linarith
  have hsn : s n ≤ n := hsm.trans ((Nat.le_mul_of_pos_left m hB).trans hBm)
  have hqQ : q ≤ (B:ℝ)*q := by nlinarith
  have hsmall : (s n:ℝ)*(s n:ℝ)*((B:ℝ)*q) ≤ (n:ℝ)/2 := by
    have x := mul_le_mul_of_nonneg_left hqm hBp.le
    have y : (B:ℝ)*m ≤ n := by exact_mod_cast hBm
    nlinarith only [x,y,show 0 ≤ (B:ℝ)*(s n:ℝ)^2*q by positivity]
  obtain ⟨f,hD,hE,hP⟩ := finite_construction (M:=M) (Finset.univ : Finset (Fin n)) hs1 ht
    (by simpa using hsn) q ((B:ℝ)*q) hqp.le (mul_pos hBp hqp) hqQ hqb (by simpa using hsmall)
  have hmu : (M:ℝ)*a = 1/2 := by
    dsimp only [M,a]
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    rw [hz]
    simp only [show z.succ-1=z by omega,Nat.cast_pow,Nat.cast_ofNat,pow_succ,one_div,inv_pow]
    field_simp
  let cost := (M:ℝ)*(M-1)*(a^2*(q/(B*q))*2)
  have ratio : q/((B:ℝ)*q) = 1/B := by field_simp
  have hc : cost ≤ l^2/2 := by
    have h1 : 1/(B:ℝ) ≤ l^2 := (div_le_iff₀ hBp).mpr (by simpa only [mul_comm] using hBlog)
    calc
      cost ≤ (M:ℝ)*M*(a^2*(q/(B*q))*2) := by
        unfold cost
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = ((M:ℝ)*a)^2 * (1/B)*2 := by rw [ratio]; ring
      _ ≤ _ := by rw [hmu]; linarith
  have hl : 0 ≤ l := hlog.le
  have hl1 : l ≤ 1/2 := hlog1
  have hcost : 1/2+cost ≤ 1 := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hl1)]
  have sz : 0 < (s n:ℝ) := by exact_mod_cast hs1
  change _ ≤ 16/9*(s n:ℝ)*((M:ℝ)*a+cost) at hE
  change (M:ℝ)*a-((M:ℝ)*a)^2-cost-16*(s n:ℝ)⁻¹^2*((s n:ℝ)*((M:ℝ)*a+cost)) ≤ _ at hP
  rw [hmu] at hE hP
  refine ⟨f,hD,hE.trans ?_,?_⟩
  · change _ ≤ (8/9+l^2)*(s n:ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left hc sz.le,mul_nonneg (sq_nonneg l) sz.le]
  · change 1/4-l^2-16/(s n:ℝ) ≤ _
    refine le_trans ?_ hP
    have herr : 16*(s n:ℝ)⁻¹^2*((s n:ℝ)*(1/2+cost)) ≤ 16/(s n:ℝ) := by
      calc
        _ = (16/(s n:ℝ))*(1/2+cost) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hcost
    linarith [sq_nonneg l]

end
end CliqueSearch.FourierTruncation
