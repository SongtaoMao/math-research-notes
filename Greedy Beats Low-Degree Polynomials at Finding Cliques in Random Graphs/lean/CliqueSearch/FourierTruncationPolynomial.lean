import CliqueSearch.FourierTruncationEnergy
import CliqueSearch.Degree
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The Fourier approximation is an explicit polynomial in the original Boolean inputs. -/
namespace CliqueSearch.FourierTruncation
open BiasedCube MvPolynomial
open scoped BigOperators
noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Polynomial representative of the character on A for unbiased inputs. -/
def signPoly (A : Finset E) : MvPolynomial E ℝ :=
  ∏ e ∈ A, (C 2 * X e - 1)

omit [Fintype E] [DecidableEq E] in
theorem signPoly_degree (A : Finset E) : (signPoly A).totalDegree ≤ A.card := by
  apply (totalDegree_finsetProd A _).trans
  calc
    _ ≤ ∑ _ ∈ A, 1 := by
      apply Finset.sum_le_sum
      intro e _
      apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa using totalDegree_mul (C (2:ℝ)) (X e)
      · simp
    _ = _ := by simp

private theorem spin_half (b : Bool) : spin (1/2) b = 2*bit b - 1 := by
  have h : Real.sqrt ((1/2 : ℝ) * (1-1/2)) = 1/2 := by
    rw [show (1/2 : ℝ) * (1-1/2) = (1/2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold spin
  rw [h]
  cases b <;> norm_num [bit]

omit [Fintype E] [DecidableEq E] in
theorem eval_signPoly (A : Finset E) (x : E → Bool) :
    eval (fun e => bit (x e)) (signPoly A) = character (1/2) A x := by
  classical
  unfold signPoly character
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [spin_half]
  simp

/-- Only monomials indexed by subsets of size at most D are included. -/
def truncatedPolynomial (D : ℕ) (a : Finset E → ℝ) : MvPolynomial E ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset E => A.card ≤ D), C (a A) * signPoly A

omit [DecidableEq E] in
theorem truncatedPolynomial_degree (D : ℕ) (a : Finset E → ℝ) :
    (truncatedPolynomial D a).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro A hA
  exact (totalDegree_mul _ _).trans (by simpa using (signPoly_degree A).trans (Finset.mem_filter.mp hA).2)

omit [DecidableEq E] in
theorem eval_truncatedPolynomial (D : ℕ) (a : Finset E → ℝ) (x : E → Bool) :
    eval (fun e => bit (x e)) (truncatedPolynomial D a) = walsh (cutoff D a) x := by
  classical
  simp only [truncatedPolynomial,map_sum,walsh,cutoff,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  split_ifs <;> simp only [map_mul,eval_C,eval_signPoly,map_zero,zero_mul]

omit [Fintype E] [DecidableEq E] in
/-- Expanding the product expressing that every edge in S is present. -/
theorem clique_walsh_expansion (S : Finset E) (x : E → Bool) :
    (∏ e ∈ S, bit (x e)) =
      (2:ℝ) ^ (-(S.card : ℤ)) * ∑ A ∈ S.powerset, character (1/2) A x := by
  classical
  have hfactor (e : E) : bit (x e) = (1/2:ℝ) * (1 + spin (1/2) (x e)) := by
    rw [spin_half]; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.prod_one_add]
  simp [character,one_div]

/-- A superposition of clique indicators has exactly the Fourier amplitudes
used in the overlap estimate. The weights may depend on the output vertex;
for the vector count use one on candidate sets containing it and zero elsewhere. -/
theorem weighted_clique_expansion {I : Type*} [Fintype I]
    (edges : I → Finset E) (w : I → ℝ) (x : E → Bool) :
    (∑ i, w i * ∏ e ∈ edges i, bit (x e)) =
      walsh (amplitude edges (fun i => w i * (2:ℝ)^(-((edges i).card : ℤ)))) x := by
  classical
  simp_rw [clique_walsh_expansion, ← mul_assoc,Finset.mul_sum]
  unfold walsh amplitude
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have subset_eq : (edges i).powerset = Finset.univ.filter (fun A : Finset E => A ⊆ edges i) := by
    ext A; simp
  rw [subset_eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  split_ifs <;> simp

end
end CliqueSearch.FourierTruncation
