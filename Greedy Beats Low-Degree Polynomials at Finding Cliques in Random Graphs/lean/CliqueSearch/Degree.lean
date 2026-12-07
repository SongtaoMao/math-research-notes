import CliqueSearch.Influence
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! The degree–influence inequality on the biased cube, for genuine polynomial scores. -/
namespace CliqueSearch.BiasedCube
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem product_coeff (p : ℝ) (a : E → Bool → ℝ) (S : Finset E) :
    coeff p (fun x => ∏ i, a i (x i)) S =
      ∏ i, ∑ b : Bool, weight p b * (a i b * if i ∈ S then spin p b else 1) := by
  classical
  rw [Fintype.prod_sum]
  unfold coeff mean
  apply Finset.sum_congr rfl
  intro x _
  simp only [atom, character, Finset.prod_mul_distrib, Fintype.prod_ite_mem]

private theorem bit_centered (p : ℝ) : ∑ b : Bool, weight p b * spin p b = 0 := by
  rw [Fintype.sum_bool]
  simp [weight, spin]
  ring

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- A monomial omitting a variable is orthogonal to every character using it. -/
theorem monomial_coeff_zero {p : ℝ} (d : E →₀ ℕ) (S : Finset E) {i : E}
    (hi : i ∈ S) (hz : d i = 0) :
    coeff p (fun x => ∏ j, bit (x j) ^ d j) S = 0 := by
  classical
  rw [product_coeff p (fun j b => bit b ^ d j)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [hi, hz] using bit_centered p

omit [DecidableEq E] in
private theorem eval_on_cube (P : MvPolynomial E ℝ) (x : E → Bool) :
    MvPolynomial.eval (fun i => bit (x i)) P =
      ∑ d ∈ P.support, MvPolynomial.coeff d P * ∏ i, bit (x i) ^ d i := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.eval_monomial]
  congr 1
  change (∏ i ∈ d.support, bit (x i) ^ d i) = _
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem coeff_eq_zero_of_totalDegree_lt (p : ℝ) (P : MvPolynomial E ℝ)
    (S : Finset E) (hS : P.totalDegree < S.card) :
    coeff p (fun x => MvPolynomial.eval (fun i => bit (x i)) P) S = 0 := by
  classical
  unfold coeff mean
  simp only [eval_on_cube, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  have hcard : d.support.card ≤ d.sum (fun _ e => e) := by
    change d.support.card ≤ ∑ i ∈ d.support, d i
    simpa using Finset.sum_le_sum (fun i (hi : i ∈ d.support) =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨i, hi, hmissing⟩ : ∃ i ∈ S, i ∉ d.support := by
    by_contra! h
    exact (not_le_of_gt hS) ((Finset.card_le_card h).trans (hcard.trans (MvPolynomial.le_totalDegree hd)))
  have hm := monomial_coeff_zero (p := p) d S hi (Finsupp.notMem_support_iff.mp hmissing)
  calc
    _ = MvPolynomial.coeff d P * coeff p (fun x => ∏ j, bit (x j)^d j) S := by
      unfold coeff mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = 0 := by rw [hm, mul_zero]

/-- Equation (4) for one score coordinate. No support or Parseval identity is assumed. -/
theorem fourierInfluence_le_degree {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (P : MvPolynomial E ℝ) {D : ℕ} (hD : P.totalDegree ≤ D) :
    fourierInfluence p (fun x => MvPolynomial.eval (fun i => bit (x i)) P) ≤
      (D : ℝ) * mean p (fun x => (MvPolynomial.eval (fun i => bit (x i)) P)^2) := by
  classical
  let f : (E → Bool) → ℝ := fun x => MvPolynomial.eval (fun i => bit (x i)) P
  change fourierInfluence p f ≤ (D : ℝ) * mean p (fun x => (f x)^2)
  simp only [pow_two, parseval hp hp', fourierInfluence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : S.card ≤ D
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mul_self_nonneg _)
  · have hz := coeff_eq_zero_of_totalDegree_lt p P S (lt_of_le_of_lt hD (lt_of_not_ge h))
    change coeff p f S = 0 at hz
    simp [hz]

end
end CliqueSearch.BiasedCube
