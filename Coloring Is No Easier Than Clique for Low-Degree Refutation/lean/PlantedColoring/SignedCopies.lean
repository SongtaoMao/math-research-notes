import PlantedColoring.GraphLaw
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Differentiating the signed count with respect to the root edge gives the
insertion in (4). A graph copy is indexed by its edge set. -/
noncomputable section
open Finset MvPolynomial
open scoped BigOperators
namespace PlantedColoring.SignedCopies
open GraphLaw Fourier

variable {E : Type*} [DecidableEq E]

def countPolynomial (C : Finset (Finset E)) : MvPolynomial E ℝ :=
  ∑ F ∈ C, ∏ g ∈ F, X g

private theorem derivative_monomial (F : Finset E) (e : E) :
    pderiv e (∏ g ∈ F, (X g : MvPolynomial E ℝ)) =
      if e ∈ F then ∏ g ∈ F.erase e, X g else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert b F hb ih =>
    rw [Finset.prod_insert hb,Derivation.leibniz,ih]
    by_cases hbe : b=e
    · subst b; simp [hb]
    · have hnb : b ∉ F.erase e := fun h => hb (Finset.mem_of_mem_erase h)
      by_cases he : e ∈ F
      · simp [Ne.symm hbe, he, Finset.erase_insert_of_ne hbe, hnb, pderiv_X_of_ne hbe]
      · simp [Ne.symm hbe, he, pderiv_X_of_ne hbe]

theorem derivative (C : Finset (Finset E)) (e : E) :
    pderiv e (countPolynomial C) =
      ∑ F ∈ C.filter (e ∈ ·), ∏ g ∈ F.erase e, X g := by
  classical
  simp only [countPolynomial,map_sum,derivative_monomial,Finset.sum_filter]

theorem insertion_eq_derivative {V H : Type*} [Fintype V] [LinearOrder V]
    (q : ℕ) (ord : H → ℕ) (C : H → Finset (Finset (Edge V))) (t : H)
    (e : Edge V) (z : Cube (Edge V)) :
    insertion q ord C t e z = (q:ℝ)^(1-(ord t:ℤ)) *
      eval (fun g => sign (z g)) (pderiv e (countPolynomial (C t))) := by
  simp [insertion,derivative]

end PlantedColoring.SignedCopies
