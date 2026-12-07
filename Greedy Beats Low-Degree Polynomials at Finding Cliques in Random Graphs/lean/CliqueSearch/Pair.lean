import CliqueSearch.Rare
import CliqueSearch.Dirichlet

/-! The covariance and energy inequalities at the endpoints of a missing edge. -/
namespace CliqueSearch.BiasedCube
noncomputable section
open scoped BigOperators
variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

/-- The change forced by a missing edge when the two row events occur. -/
theorem edge_covariance (w : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) (A B : Ω → Bool)
    (f g : Ω → ℝ)
    (hmiss : ∀ y, f y+g y ≤ 1) (a : ℝ)
    (hind : (∑ y, w y * (bit (A y) * bit (B y))) =
      (∑ y, w y * bit (A y)) * ∑ y, w y * bit (B y))
    (hA : (∑ y, w y * (bit (A y)*(1-f y))) ≤ (1-a) * ∑ y, w y * bit (A y))
    (hB : (∑ y, w y * (bit (B y)*(1-g y))) ≤ (1-a) * ∑ y, w y * bit (B y)) :
    (2*a-1) * (∑ y, w y * bit (A y)) * (∑ y, w y * bit (B y)) ≤
      ((∑ y, w y * (bit (A y)*(1-f y)*bit (B y))) -
        (∑ y, w y * (bit (A y)*(1-f y))) * ∑ y, w y * bit (B y)) +
      ((∑ y, w y * (bit (B y)*(1-g y)*bit (A y))) -
        (∑ y, w y * (bit (B y)*(1-g y))) * ∑ y, w y * bit (A y)) := by
  let u := ∑ y, w y * bit (A y)
  let v := ∑ y, w y * bit (B y)
  have hb (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hb _)
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hb _)
  have hpair :
      (∑ y, w y * (bit (A y)*bit (B y))) ≤
        (∑ y, w y*(bit (A y)*(1-f y)*bit (B y))) +
        ∑ y, w y*(bit (B y)*(1-g y)*bit (A y)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro y _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw y)
    cases A y <;> cases B y <;> simp [bit] <;> linarith [hmiss y]
  rw [hind] at hpair
  have hA' := mul_le_mul_of_nonneg_right hA hv
  have hB' := mul_le_mul_of_nonneg_right hB hu
  dsimp only [u,v] at hA' hB'
  nlinarith only [hpair, hA', hB']

/-- Cauchy–Schwarz over arbitrary exposed coordinates. The weights need not sum to one. -/
theorem restricted_row_covariance_sq_le {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (w : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) (A : Ω → Bool)
    (B : (E → Bool) → ℝ) (f : Ω → (E → Bool) → ℝ) :
    (∑ y, w y * (-bit (A y) * covariance p (f y) B))^2 ≤
      (∑ y, w y * bit (A y)) * (inverseEnergy p B * ∑ y, w y * fourierInfluence p (f y)) := by
  have hR : 0 ≤ inverseEnergy p B := Finset.sum_nonneg fun _ _ => by positivity
  have hI (y : Ω) : 0 ≤ fourierInfluence p (f y) :=
    Finset.sum_nonneg fun _ _ => by positivity
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_sq]
  calc
    _ ≤ (∑ y, w y * bit (A y)) *
          ∑ y, w y * (inverseEnergy p B * fourierInfluence p (f y)) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro y _; cases ha : A y <;> simp [bit, hw]
      · intro y _; exact mul_nonneg (hw y) (mul_nonneg hR (hI y))
      · intro y _
        cases ha : A y
        · simp [bit]
        · simp only [bit, ↓reduceIte, one_mul, mul_one]
          have h := mul_le_mul_of_nonneg_left (covariance_sq_le hp h1 (f y) B) (sq_nonneg (w y))
          nlinarith only [h]
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring

/-- After all edges outside the other row are exposed, its event B is fixed
as a function of independent fresh bits. Cauchy–Schwarz gives the factor Pr(A). -/
theorem row_covariance_sq_le {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (w : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) (A : Ω → Bool)
    (B : (E → Bool) → ℝ) (f : Ω → (E → Bool) → ℝ) :
    ((∑ y, w y * mean p (fun x => bit (A y) * (1-f y x) * B x)) -
      (∑ y, w y * mean p (fun x => bit (A y) * (1-f y x))) * mean p B)^2 ≤
        (∑ y, w y * bit (A y)) * inverseEnergy p B *
          ∑ y, w y * ∑ e, edgeInfluence p e (f y) := by
  have hone : (∑ x : E → Bool, atom p x) = 1 := by simpa [mean] using (mean_one (E:=E) p)
  have hm (y : Ω) :
      mean p (fun x => bit (A y)*(1-f y x)*B x) -
        mean p (fun x => bit (A y)*(1-f y x)) * mean p B =
      - (bit (A y) * covariance p (f y) B) := by
    cases ha : A y <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul]
    · simp [mean]
    · simp only [covariance, mean, sub_mul, one_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hone]
      ring
  have heq : (∑ y, w y * mean p (fun x => bit (A y) * (1-f y x) * B x)) -
      (∑ y, w y * mean p (fun x => bit (A y) * (1-f y x))) * mean p B =
      - ∑ y, w y * (bit (A y) * covariance p (f y) B) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [mul_assoc, ← mul_sub, hm, mul_neg]
  simp only [heq, neg_sq, total_edgeInfluence_eq hp h1]
  simpa only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_sq, mul_assoc] using
    restricted_row_covariance_sq_le hp h1 w hw A B f

/-- A good pair has u and v at least half their unconditioned probabilities.
The two covariance bounds force an energy cost proportional to L times their product. -/
theorem good_pair_energy {d L C x y u v R₁ R₂ J₁ J₂ h k : ℝ}
    (hd : 0 ≤ d) (hL : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (hy : 0 ≤ y) (hxu : x ≤ 2*u) (hyv : y ≤ 2*v)
    (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (hR₁ : L*R₁ ≤ C*u) (hR₂ : L*R₂ ≤ C*v)
    (hh : h^2 ≤ u*R₂*J₁) (hk : k^2 ≤ v*R₁*J₂)
    (hcov : d*u*v ≤ h+k) :
    d^2 * L * x * y ≤ 8*C*(J₁+J₂) := by
  have hD := mul_self_le_mul_self (mul_nonneg (mul_nonneg hd hu.le) hv.le) hcov
  have hs : (d*u*v)^2 ≤ 2*(h^2+k^2) := by nlinarith [sq_nonneg (h-k)]
  have hcost : (d^2*L*u*v)*(u*v) ≤ (2*C*(J₁+J₂))*(u*v) := by
    have h₁ := mul_le_mul_of_nonneg_right hR₂ (mul_nonneg hu.le hJ₁)
    have h₂ := mul_le_mul_of_nonneg_right hR₁ (mul_nonneg hv.le hJ₂)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add hh hk) hL.le
    have h₄ := mul_le_mul_of_nonneg_left hs hL.le
    nlinarith only [h₁, h₂, h₃, h₄]
  have hcancel := le_of_mul_le_mul_right hcost (mul_pos hu hv)
  have hxy := mul_le_mul hxu hyv hy (by positivity)
  have hlast := mul_le_mul_of_nonneg_left hxy (mul_nonneg (sq_nonneg d) hL.le)
  nlinarith only [hcancel, hlast]

end
end CliqueSearch.BiasedCube
