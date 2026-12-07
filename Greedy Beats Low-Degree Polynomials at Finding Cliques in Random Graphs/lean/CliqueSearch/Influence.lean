import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fourier covariance on the biased Boolean cube used in Lemma 2.1. -/
namespace CliqueSearch.BiasedCube

open scoped BigOperators
noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Probability mass and normalized coordinate of one Bernoulli edge. -/
def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def spin (p : ℝ) (b : Bool) : ℝ := ((if b then 1 else 0) - p) / Real.sqrt (p*(1-p))

def atom (p : ℝ) (x : E → Bool) : ℝ := ∏ i, weight p (x i)

def character (p : ℝ) (S : Finset E) (x : E → Bool) : ℝ := ∏ i ∈ S, spin p (x i)

def mean (p : ℝ) (v : (E → Bool) → ℝ) : ℝ := ∑ x, atom p x * v x

def coeff (p : ℝ) (v : (E → Bool) → ℝ) (S : Finset E) : ℝ :=
  mean p fun x => v x * character p S x

private theorem one_edge_kernel {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : Bool) :
    weight p y * (1+spin p x * spin p y) = if x=y then 1 else 0 := by
  have hv : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  have hroot := Real.sq_sqrt hv.le
  have hne := (Real.sqrt_pos_of_pos hv).ne'
  cases x <;> cases y <;> simp [weight, spin] <;> field_simp <;>
    (try right) <;> nlinarith [hroot, congrArg (fun t : ℝ => p*t) hroot]

omit [DecidableEq E] in
/-- Pointwise inversion kernel, including the atom weight. -/
theorem kernel {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : E → Bool) :
    atom p y * (∑ S : Finset E, character p S x * character p S y) =
      if x=y then 1 else 0 := by
  classical
  have hfactor :
      (∑ S : Finset E, character p S x * character p S y) =
        ∏ i, (1 + spin p (x i) * spin p (y i)) := by
    rw [Finset.prod_one_add]
    simp [character, Finset.prod_mul_distrib]
  rw [hfactor, atom, ← Finset.prod_mul_distrib]
  simp_rw [one_edge_kernel hp hp']
  split_ifs with h
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem inversion {p : ℝ} (hp : 0 < p) (hp' : p < 1) (v : (E → Bool) → ℝ) (x : E → Bool) :
    ∑ S : Finset E, coeff p v S * character p S x = v x := by
  classical
  simp only [coeff, mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, v y * (atom p y * ∑ S : Finset E, character p S x * character p S y) := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ = v x := by simp [kernel hp hp']

/-- Parseval's bilinear identity for possibly biased independent edges. -/
theorem parseval {p : ℝ} (hp : 0 < p) (hp' : p < 1) (f g : (E → Bool) → ℝ) :
    mean p (fun x => f x * g x) = ∑ S, coeff p f S * coeff p g S := by
  classical
  calc
    _ = ∑ x, ∑ S : Finset E, coeff p f S * (atom p x * (g x * character p S x)) := by
      unfold mean
      apply Finset.sum_congr rfl
      intro x _
      calc
        atom p x * (f x * g x) =
            (∑ S, coeff p f S * character p S x) * (atom p x * g x) := by
          rw [inversion hp hp']; ring
        _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by rw [Finset.sum_comm]; simp [coeff, mean, Finset.mul_sum]

def covariance (p : ℝ) (v a : (E → Bool) → ℝ) : ℝ :=
  mean p (fun x => v x * a x) - mean p v * mean p a

def fourierInfluence (p : ℝ) (v : (E → Bool) → ℝ) : ℝ :=
  ∑ S : Finset E, S.card * (coeff p v S)^2

def inverseEnergy (p : ℝ) (v : (E → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset E)).erase ∅, (coeff p v S)^2 / S.card

/-- Second inequality in Lemma 2.1; valid for every real-valued event function. -/
theorem covariance_sq_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) (v a : (E → Bool) → ℝ) :
    covariance p v a ^ 2 ≤ fourierInfluence p v * inverseEnergy p a := by
  classical
  let B := (Finset.univ : Finset (Finset E)).erase ∅
  have hzero (f : (E → Bool) → ℝ) : coeff p f ∅ = mean p f := by
    simp [coeff, character]
  have hcov : covariance p v a = ∑ S ∈ B, coeff p v S * coeff p a S := by
    unfold covariance
    rw [parseval hp hp', ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset E))]
    simp [B, hzero]
  have hI : fourierInfluence p v = ∑ S ∈ B, S.card * (coeff p v S)^2 := by
    unfold fourierInfluence
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset E))]
    simp [B]
  rw [hcov, hI, inverseEnergy]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; positivity
  · intros; positivity
  · intro S hS
    have hne := (Finset.mem_erase.mp hS).1
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    field_simp
    nlinarith [sq_nonneg (coeff p v S), sq_nonneg (coeff p a S)]

end
end CliqueSearch.BiasedCube

namespace CliqueSearch
open scoped BigOperators

/-- The ordered form of (13). Each endpoint loses at most `r` partners.
Taking `r = 4 L/q²` and dividing by two gives the unordered-pair estimate. -/
theorem good_pair_weight {V : Type*} [DecidableEq V] (B : Finset V)
    (u : V → ℝ) (bad : V → V → Prop) [DecidableRel bad] (r w : ℝ)
    (hu : ∀ i ∈ B, 0 ≤ u i) (hw : ∀ i ∈ B, u i ≤ w)
    (hr : ∀ i ∈ B, ((B.filter (bad i)).card : ℝ) ≤ r) :
    (∑ i ∈ B, u i)^2 - (1+2*r)*w*(∑ i ∈ B, u i) ≤
      ∑ i ∈ B, ∑ j ∈ B, if i ≠ j ∧ ¬bad i j ∧ ¬bad j i then u i*u j else 0 := by
  classical
  let d := fun i j => if i = j then u i*u j else 0
  let v := fun i j => if bad i j then u i*u j else 0
  let G := fun i j => if i ≠ j ∧ ¬bad i j ∧ ¬bad j i then u i*u j else 0
  have hdecomp : (∑ i ∈ B, u i)^2 ≤
      (∑ i ∈ B, ∑ j ∈ B, G i j) + (∑ i ∈ B, ∑ j ∈ B, d i j) +
      (∑ i ∈ B, ∑ j ∈ B, v i j) + (∑ i ∈ B, ∑ j ∈ B, v j i) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hpos := mul_nonneg (hu i hi) (hu j hj)
    by_cases he : i = j
    · subst i
      by_cases h : bad j j <;> simp [G, d, v, h] <;> nlinarith [sq_nonneg (u j)]
    · by_cases h1 : bad i j <;> by_cases h2 : bad j i <;>
        simp [G,d,v,he,h1,h2,mul_comm (u j) (u i)] <;> linarith
  have hd : (∑ i ∈ B, ∑ j ∈ B, d i j) ≤ (∑ i ∈ B, u i)*w := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simpa [d, hi] using mul_le_mul_of_nonneg_left (hw i hi) (hu i hi)
  have horiz : (∑ i ∈ B, ∑ j ∈ B, v i j) ≤ (∑ i ∈ B, u i)*(r*w) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hw0 : 0 ≤ w := (hu i hi).trans (hw i hi)
    calc
      _ = ∑ j ∈ B.filter (bad i), u i * u j := by simp [v, Finset.sum_filter]
      _ ≤ ∑ _j ∈ B.filter (bad i), u i * w := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hw j (Finset.mem_filter.mp hj).1) (hu i hi)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right (hr i hi) (mul_nonneg (hu i hi) hw0)]
  have hvert : (∑ i ∈ B, ∑ j ∈ B, v j i) ≤ (∑ i ∈ B, u i)*(r*w) := by
    rwa [Finset.sum_comm]
  change _ ≤ ∑ i ∈ B, ∑ j ∈ B, G i j
  linarith

end CliqueSearch
