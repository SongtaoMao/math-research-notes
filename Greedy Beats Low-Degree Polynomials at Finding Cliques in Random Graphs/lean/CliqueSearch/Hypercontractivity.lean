import CliqueSearch.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A biased Boolean cube fourth-moment estimate for the rare-event bound. -/
namespace CliqueSearch.BiasedCube
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A convenient (nonoptimal) positive noise correlation. -/
def noiseRadius (p : ℝ) : ℝ := Real.sqrt (p*(1-p))/2

theorem noiseRadius_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < noiseRadius p :=
  div_pos (Real.sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hp'))) (by norm_num)

theorem noiseRadius_lt_one {p : ℝ} (hp : 0 < p) (hp' : p < 1) : noiseRadius p < 1 := by
  unfold noiseRadius
  have h := Real.sq_sqrt (mul_pos hp (sub_pos.mpr hp')).le
  nlinarith [sq_nonneg (p-1/2), Real.sqrt_nonneg (p*(1-p))]

/-- Taylor majorant whose linear term averages to zero. -/
private theorem fourth_majorant (a b t : ℝ) (ht : t^2 ≤ 1/4) :
    (a+t*b)^4 ≤ (a^2+b^2)^2 + 4*a^3*t*b := by
  have ht4 : t^4 ≤ 1/16 := by
    have h := mul_self_le_mul_self (sq_nonneg t) ht
    nlinarith
  have hab := mul_nonneg (sq_nonneg (a*b)) (sub_nonneg.mpr ht)
  have h4 := mul_nonneg (by positivity : 0 ≤ b^4) (sub_nonneg.mpr ht4)
  nlinarith [sq_nonneg (a*t*b-t^2*b^2), sq_nonneg (b^2)]

/-- Two-point 2-to-4 estimate. -/
theorem edge_fourth {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a b : ℝ) :
    (∑ x : Bool, weight p x * (a + noiseRadius p * spin p x * b)^4) ≤ (a^2+b^2)^2 := by
  have hne := (Real.sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hp'))).ne'
  have hm (x : Bool) : noiseRadius p * spin p x = ((if x then 1 else 0)-p)/2 := by
    unfold noiseRadius spin
    field_simp
  have ht (x : Bool) : (((if x then 1 else 0)-p)/2)^2 ≤ 1/4 := by
    cases x <;> simp <;> nlinarith [mul_nonneg hp.le (sub_pos.mpr hp').le]
  rw [Fintype.sum_bool, hm, hm]
  simp only [weight, Bool.false_eq_true, ↓reduceIte] at *
  have h1 := mul_le_mul_of_nonneg_left (fourth_majorant a b _ (ht true)) hp.le
  have h0 := mul_le_mul_of_nonneg_left (fourth_majorant a b _ (ht false)) (sub_pos.mpr hp').le
  simp at h0 h1
  linarith

/-- A mismatch at one coordinate integrates to zero against the centered bit. -/
private theorem sum_weight (p : ℝ) : ∑ b : Bool, weight p b = 1 := by
  rw [Fintype.sum_bool]
  simp [weight]

theorem mean_one (p : ℝ) : mean p (fun _ : E → Bool => 1) = 1 := by
  classical
  simp only [mean, atom, mul_one]
  rw [← Fintype.prod_sum (fun (_ : E) (b : Bool) => weight p b)]
  simp only [sum_weight, Finset.prod_const_one]

def paste (e : E) (x : {i // i ≠ e} → Bool) (b : Bool) (i : E) : Bool :=
  if hi : i = e then b else x ⟨i,hi⟩

private def pasteEquiv (e : E) : (({i // i ≠ e} → Bool) × Bool) ≃ (E → Bool) where
  toFun z := paste e z.1 z.2
  invFun x := (fun i => x i.1, x e)
  left_inv z := by
    cases z with
    | mk x b =>
      apply Prod.ext
      · funext i
        simp [paste, i.property]
      · simp [paste]
  right_inv x := by ext i; by_cases h : i = e <;> simp [paste, h]

def otherMass (p : ℝ) (e : E) (x : {i // i ≠ e} → Bool) : ℝ :=
  ∏ i ∈ Finset.univ.erase e, weight p (paste e x false i)

private theorem atom_paste (p : ℝ) (e : E) (x : {i // i ≠ e} → Bool) (b : Bool) :
    atom p (paste e x b) = otherMass p e x * weight p b := by
  classical
  unfold atom otherMass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [paste, (Finset.mem_erase.mp hi).1]
  · simp [paste]

theorem mean_split (p : ℝ) (e : E) (f : (E → Bool) → ℝ) :
    mean p f = ∑ x, otherMass p e x * ∑ b : Bool, weight p b * f (paste e x b) := by
  classical
  unfold mean
  rw [← (pasteEquiv e).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change atom p (paste e x b) * f (paste e x b) = _
  rw [atom_paste, mul_assoc]

omit [DecidableEq E] in
private theorem atom_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (x : E → Bool) :
    0 ≤ atom p x := by
  apply Finset.prod_nonneg
  intro i _
  cases h : x i <;> simp [weight, hp, h1]

private theorem mean_holder (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (u v : (E → Bool) → ℝ) :
    mean p (fun x => u x^2*v x^2)^2 ≤ mean p (fun x => u x^4) * mean p (fun x => v x^4) := by
  unfold mean
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro x _
    exact mul_nonneg (atom_nonneg hp h1 _) (by positivity)
  · intro x _
    exact mul_nonneg (atom_nonneg hp h1 _) (by positivity)
  · intros
    exact le_of_eq (by ring)

def noisePolynomial (p : ℝ) (B : Finset E) (a : Finset E → ℝ) (x : E → Bool) : ℝ :=
  ∑ S ∈ B.powerset, a S * noiseRadius p ^ S.card * character p S x

private theorem noise_insert (p : ℝ) (B : Finset E) {e : E} (he : e ∉ B)
    (a : Finset E → ℝ) (x : E → Bool) :
    noisePolynomial p (insert e B) a x =
      noisePolynomial p B a x +
      noiseRadius p * spin p (x e) * noisePolynomial p B (fun S => a (insert e S)) x := by
  classical
  simp only [noisePolynomial, Finset.sum_powerset_insert he]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have h : e ∉ S := fun hh => he (Finset.mem_powerset.mp hS hh)
  rw [Finset.card_insert_of_notMem h, pow_succ]
  simp [character, h]
  ring

omit [Fintype E] in
private theorem noise_paste (p : ℝ) (B : Finset E) {e : E} (he : e ∉ B)
    (a : Finset E → ℝ) (x : {i // i ≠ e} → Bool) (b : Bool) :
    noisePolynomial p B a (paste e x b) = noisePolynomial p B a (paste e x false) := by
  classical
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hh : i ≠ e := by
    rintro rfl
    exact he (Finset.mem_powerset.mp hS hi)
  simp [paste, hh]

private theorem mean_const (p c : ℝ) : mean p (fun _ : E → Bool => c) = c := by
  have h := mean_one (E := E) p
  unfold mean at *
  simp only [mul_one] at h
  rw [← Finset.sum_mul, h, one_mul]

/-- Tensorization by induction on the active coordinates of a Walsh polynomial.
Every norm and expectation is computed with the actual Bernoulli atom weights. -/
theorem noisy_fourth_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) (B : Finset E) :
    ∀ a : Finset E → ℝ, mean p (fun x => noisePolynomial p B a x ^ 4) ≤
      (∑ S ∈ B.powerset, (a S)^2)^2 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro a
    simp only [noisePolynomial, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, character, Finset.prod_empty, mul_one, mean_const]
    exact le_of_eq (by ring)
  | @insert e B he ih =>
    intro a
    let a' := fun S => a (insert e S)
    let u := noisePolynomial p B a
    let v := noisePolynomial p B a'
    let A := ∑ S ∈ B.powerset, (a S)^2
    let C := ∑ S ∈ B.powerset, (a' S)^2
    have hu : mean p (fun x => u x ^ 4) ≤ A^2 := ih a
    have hv : mean p (fun x => v x ^ 4) ≤ C^2 := ih a'
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpoint : mean p (fun x => noisePolynomial p (insert e B) a x ^ 4) ≤
        mean p (fun x => (u x^2+v x^2)^2) := by
      rw [mean_split p e, mean_split p e]
      apply Finset.sum_le_sum
      intro z _
      have hm : 0 ≤ otherMass p e z := by
        apply Finset.prod_nonneg
        intro i _
        cases hh : paste e z false i <;> simp [weight, hp.le, hp'.le]
      apply mul_le_mul_of_nonneg_left _ hm
      simp only [noise_insert p B he, u, v, a']
      simp_rw [noise_paste p B he a z, noise_paste p B he (fun S => a (insert e S)) z]
      simp only [paste, dif_pos rfl]
      rw [← Finset.sum_mul, sum_weight, one_mul]
      apply edge_fourth hp hp'
    have hp4 : 0 ≤ mean p (fun x => v x^4) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (atom_nonneg hp.le hp'.le x) (by positivity)
    have hp2 : 0 ≤ mean p (fun x => u x^2*v x^2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (atom_nonneg hp.le hp'.le x) (by positivity)
    have hcross : mean p (fun x => u x^2*v x^2) ≤ A*C := by
      apply (sq_le_sq₀ hp2 (mul_nonneg hA hC)).1
      calc
        _ ≤ _ := mean_holder p hp.le hp'.le u v
        _ ≤ A^2*C^2 := mul_le_mul hu hv hp4 (sq_nonneg _)
        _ = _ := by ring
    have hexpand : mean p (fun x => (u x^2+v x^2)^2) =
        mean p (fun x => u x^4) + 2*mean p (fun x => u x^2*v x^2) +
          mean p (fun x => v x^4) := by
      unfold mean
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [Finset.sum_powerset_insert he]
    change _ ≤ (A+C)^2
    rw [hexpand] at hpoint
    nlinarith

end
end CliqueSearch.BiasedCube
