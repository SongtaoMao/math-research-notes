import CliqueSearch.Hypercontractivity
import Mathlib.Tactic.FieldSimp

/-! Fourth moment of a degree-bounded score on the biased hyperedge cube.
The estimate is uniform over the number of admissible hyperedges. -/
noncomputable section
namespace CliqueSearch.BiasedCube
open scoped BigOperators

theorem polynomial_fourth_bound {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (D : ℕ) (P : MvPolynomial E ℝ)
    (hd : P.totalDegree ≤ D) :
    let f := fun x : E → Bool => MvPolynomial.eval (fun i => bit (x i)) P
    mean p (fun x => f x ^ 4) ≤
      ((noiseRadius p)⁻¹ ^ 4)^D * (mean p (fun x => f x ^ 2))^2 := by
  classical
  intro f
  let r := noiseRadius p
  have hr : 0 < r := noiseRadius_pos hp hp'
  have hu : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 (noiseRadius_lt_one hp hp').le
  let a := fun S : Finset E => coeff p f S * r⁻¹^S.card
  have hi (x : E → Bool) : noisePolynomial p Finset.univ a x = f x := by
    rw [← inversion hp hp' f x]
    simp only [noisePolynomial,Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [a,r]
    rw [mul_assoc (coeff p f S), ← mul_pow, inv_mul_cancel₀ hr.ne',one_pow,mul_one]
  have hterm (S : Finset E) : a S ^ 2 ≤ (r⁻¹ ^ D)^2 * coeff p f S ^ 2 := by
    by_cases small : S.card ≤ D
    · have hx : r⁻¹ ^ S.card ≤ r⁻¹ ^ D := pow_le_pow_right₀ hu small
      simpa [a,mul_pow,mul_comm] using mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hx 2) (sq_nonneg (coeff p f S))
    · have h0 : coeff p f S = 0 := coeff_eq_zero_of_totalDegree_lt p P S (by omega)
      simp [a,h0]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hterm S)
  rw [← Finset.mul_sum] at hsum
  have hparse : (∑ S : Finset E, coeff p f S ^ 2) = mean p (fun x => f x^2) := by
    simpa [pow_two] using (parseval hp hp' f f).symm
  rw [hparse] at hsum
  have hfour := noisy_fourth_le hp hp' Finset.univ a
  simp only [Finset.powerset_univ,hi] at hfour
  calc
    _ ≤ (∑ S : Finset E, a S ^ 2)^2 := hfour
    _ ≤ ((r⁻¹^D)^2 * mean p (fun x => f x^2))^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun S _ => sq_nonneg (a S)) hsum 2
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]; congr 2; ring

end CliqueSearch.BiasedCube
