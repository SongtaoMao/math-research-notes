import CliqueSearch.Influence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

/-! # How many coordinates can be biased by a rare event?

This proves Lemma 2.2 with its constant by using Mathlib's Hoeffding lemma
on one Bernoulli variable and a product calculation on the finite cube.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CliqueSearch.BiasedCube
noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

def eventMass (p : ℝ) (A : Finset (E → Bool)) : ℝ := ∑ x ∈ A, atom p x

private def center (p : ℝ) (b : Bool) : ℝ := (1-p) - (if b then 0 else 1)

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    0 ≤ weight p b := by cases b <;> simp [weight, hp, h1]

omit [DecidableEq E] in
private theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (x : E → Bool) :
    0 ≤ atom p x := Finset.prod_nonneg fun _ _ => weight_nonneg hp h1 _

/-- For a Bernoulli bit, its centered indicator lies in an interval of length one. -/
private theorem oneBit_mgf {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (t : ℝ) :
    (∑ b : Bool, weight p b * Real.exp (t * center p b)) ≤ Real.exp (t^2 / 8) := by
  let P : unitInterval := ⟨p, hp, h1⟩
  let μ := bernoulliMeasure true false P
  have hc : ∫ b, center p b ∂μ = 0 := by
    rw [show μ = bernoulliMeasure true false P from rfl, integral_bernoulliMeasure]
    simp [center, P, smul_eq_mul]
    ring
  have hb : ∀ᵐ b ∂μ, center p b ∈ Set.Icc (-p) (1-p) := Filter.Eventually.of_forall (by
    intro b
    cases b <;> simp [center, Set.mem_Icc])
  have hg := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite _).aemeasurable hb hc).mgf_le t
  rw [mgf, show μ = bernoulliMeasure true false P from rfl, integral_bernoulliMeasure] at hg
  rw [Fintype.sum_bool]
  simp [P, weight, smul_eq_mul, show 1-p- -p = 1 by ring, add_comm] at hg ⊢
  rw [show t^2 / 8 = ((2:ℝ)^2)⁻¹ * t^2 / 2 by ring]
  exact hg

private def tilt (p : ℝ) (B : Finset E) (x : E → Bool) := ∑ i ∈ B, center p (x i)

theorem subset_mgf {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (t : ℝ) (B : Finset E) :
    mean p (fun x => Real.exp (t * tilt p B x)) ≤ Real.exp (B.card * (t^2/8)) := by
  classical
  let m (i : E) (b : Bool) := weight p b * (if i ∈ B then Real.exp (t * center p b) else 1)
  have hm : mean p (fun x => Real.exp (t * tilt p B x)) = ∏ i, ∑ b : Bool, m i b := by
    rw [Fintype.prod_sum]
    unfold mean
    apply Finset.sum_congr rfl
    intro x hx
    simp only [m, tilt, atom, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.mul_sum, Real.exp_sum]
  rw [hm, Real.exp_nat_mul]
  calc
    _ ≤ ∏ i : E, (if i ∈ B then Real.exp (t^2/8) else 1) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact Finset.sum_nonneg fun b _ => mul_nonneg (weight_nonneg hp h1 b) (by
          split <;> positivity)
      · intro i hi
        by_cases h : i ∈ B
        · simpa [m,h] using oneBit_mgf hp h1 t
        · simp [m,h,weight]
    _ = _ := by simp

/-- Joint mass of the rare event and an absent coordinate. -/
def absentMass (p : ℝ) (A : Finset (E → Bool)) (i : E) : ℝ :=
  eventMass p (A.filter (fun x => x i = false))

omit [DecidableEq E] in
private theorem restrictedTilt (p : ℝ) (A : Finset (E → Bool)) (B : Finset E)
    (hb : ∀ i ∈ B, absentMass p A i ≤ (1-p) * eventMass p A / 2) :
    (B.card : ℝ) * (1-p) * eventMass p A / 2 ≤ ∑ x ∈ A, atom p x * tilt p B x := by
  classical
  have hs (i : E) : ∑ x ∈ A, atom p x * center p (x i) =
      (1-p) * eventMass p A - absentMass p A i := by
    simp only [center, eventMass, absentMass, Finset.sum_filter, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x hx; ring
    · apply Finset.sum_congr rfl; intro x hx; cases x i <;> simp
  simp only [tilt, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hs]
  calc
    _ = ∑ _i ∈ B, (1-p) * eventMass p A / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => by linarith [hb i hi]

private theorem exp_tangent (v z : ℝ) : Real.exp v * (1 + (z-v)) ≤ Real.exp z := by
  calc
    _ ≤ Real.exp v * Real.exp (z-v) := by
      gcongr
      linarith [Real.add_one_le_exp (z-v)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The bound for any collection of coordinates whose conditional absence
probabilities on the event are at most half their original value. -/
theorem biased_coordinate_count {p : ℝ} (hp : 0 ≤ p) (h1 : p < 1)
    (A : Finset (E → Bool)) (hA : 0 < eventMass p A) (B : Finset E)
    (hb : ∀ i ∈ B, absentMass p A i ≤ (1-p) * eventMass p A / 2) :
    (B.card : ℝ) ≤ 2 / (1-p)^2 * Real.log (1 / eventMass p A) := by
  classical
  let q := 1-p
  let u := eventMass p A
  let k : ℝ := B.card
  let t := 2*q
  let v := k*q^2
  have hq : 0 < q := sub_pos.mpr h1
  have ha (x : E → Bool) : 0 ≤ atom p x := atom_nonneg hp h1.le x
  have hmean := restrictedTilt p A B hb
  have hsum : 0 ≤ t*(∑ x ∈ A, atom p x * tilt p B x) - v*u := by
    change k * q * u / 2 ≤ ∑ x ∈ A, atom p x * tilt p B x at hmean
    dsimp only [t,v]
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hmean)]
  have hmgf : u * Real.exp v ≤ Real.exp (k*(t^2/8)) := calc
    _ ≤ u * Real.exp v + Real.exp v * (t*(∑ x ∈ A, atom p x * tilt p B x) - v*u) :=
      le_add_of_nonneg_right (mul_nonneg (Real.exp_pos v).le hsum)
    _ = ∑ x ∈ A, (atom p x * Real.exp v +
        Real.exp v * (t*(atom p x * tilt p B x) - v*atom p x)) := by
      simp only [u,eventMass, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ A, atom p x * Real.exp (t*tilt p B x) := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ = atom p x * (Real.exp v * (1 + (t*tilt p B x-v))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_tangent _ _) (ha x)
    _ ≤ mean p (fun x => Real.exp (t*tilt p B x)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ => mul_nonneg (ha x) (Real.exp_pos _).le)
    _ ≤ _ := subset_mgf hp h1.le t B
  have hlog := Real.log_le_log (mul_pos hA (Real.exp_pos v)) hmgf
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  change k ≤ 2 / q^2 * Real.log (1/u)
  rw [one_div, Real.log_inv, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hq)]
  dsimp only [v,t] at hlog
  change _ + _ ≤ _ at hlog
  nlinarith [hlog]

/-- Lemma 2.2. Conditional on a coordinate being absent, the event
has less than half its original probability for at most this many coordinates. -/
theorem rare_conditioned_absence_count {p : ℝ} (hp : 0 ≤ p) (h1 : p < 1)
    (A : Finset (E → Bool)) (hA : 0 < eventMass p A) :
    ((Finset.univ.filter (fun i : E => absentMass p A i / (1-p) < eventMass p A / 2)).card : ℝ)
      ≤ 2 / (1-p)^2 * Real.log (1 / eventMass p A) := by
  apply biased_coordinate_count hp h1 A hA
  intro i hi
  have h := (div_lt_iff₀ (sub_pos.mpr h1)).mp (Finset.mem_filter.mp hi).2
  linarith

end
end CliqueSearch.BiasedCube
