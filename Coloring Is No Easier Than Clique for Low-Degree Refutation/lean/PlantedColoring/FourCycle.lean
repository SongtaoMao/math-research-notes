import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Hilbert-space inequality underlying the signed four-cycle obstruction.
The supremum definition of squared Hilbert--Schmidt energy allows arbitrary
real Hilbert spaces and an infinite answer. -/
noncomputable section
open scoped BigOperators ENNReal RealInnerProductSpace
open Finset
namespace PlantedColoring.FourCycle

/-- The fourth powers of m nonnegative masses with sum one sum to at least m⁻³. -/
theorem mass_fourth {m : ℕ} (p : Fin m → ℝ) (_hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    1 / (m:ℝ)^3 ≤ ∑ i, (p i)^4 := by
  have h1 := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ : Fin m => 1) p
  have h2 := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ : Fin m => 1) (fun i => (p i)^2)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,ht] at h1 h2
  have h4 (i : Fin m) : (p i^2)^2 = p i^4 := by ring
  simp only [h4] at h2
  have hm : 0 < (m:ℝ) := by
    by_contra! h
    have : (m:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this,zero_mul] at h1; norm_num at h1
  apply (div_le_iff₀ (pow_pos hm _)).mpr
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 2
  calc
    (1:ℝ) = 1^2 := by norm_num
    _ ≤ _ := hs
    _ = (m:ℝ)^2 * (∑ i, (p i)^2)^2 := by ring
    _ ≤ (m:ℝ)^2 * ((m:ℝ)*∑ i, (p i)^4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared Hilbert--Schmidt norm of T², defined by testing every finite
orthonormal family. This definition also applies on nonseparable spaces. -/
def fourthEnergy (T : E →L[ℝ] E) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (u : Fin m → E) (_ : Orthonormal ℝ u),
    ENNReal.ofReal (∑ i, ‖T (T (u i))‖^2)

/-- The diagonal matrix coefficients forced by the positive-mass color cells
give the universal m⁻³ bound, for an arbitrary real inner product space. -/
theorem orthonormal_obstruction {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (u : Fin m → E) (hu : Orthonormal ℝ u)
    (T : E →L[ℝ] E) (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hcell : ∀ i, inner ℝ (u i) (T (u i)) = -p i) :
    ENNReal.ofReal (1 / (m:ℝ)^3) ≤ fourthEnergy T := by
  have h1 (i : Fin m) : p i ≤ ‖T (u i)‖ := by
    have h := abs_real_inner_le_norm (u i) (T (u i))
    simpa only [hcell,abs_neg,abs_of_nonneg (hp i),hu.norm_eq_one,one_mul] using h
  have h2 (i : Fin m) : ‖T (u i)‖^2 ≤ ‖T (T (u i))‖ := by
    have h := real_inner_le_norm (u i) (T (T (u i)))
    simpa only [← hT (u i) (T (u i)),real_inner_self_eq_norm_sq,hu.norm_eq_one,one_mul] using h
  have h4 (i : Fin m) : p i^4 ≤ ‖T (T (u i))‖^2 := by
    have h := (pow_le_pow_left₀ (hp i) (h1 i) 2).trans (h2 i)
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 2
  refine (ENNReal.ofReal_le_ofReal ((mass_fourth p hp ht).trans (sum_le_sum fun i _ => h4 i))).trans ?_
  exact le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu le_rfl))

section FiniteKernel
variable {Ω : Type*} [Fintype Ω]

private def av (s : Finset Ω) (μ f : Ω → ℝ) := ∑ x ∈ s, μ x * f x

omit [Fintype Ω] in
private theorem av_mul (s : Finset Ω) (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    av s μ (fun x => c*f x) = c*av s μ f := by
  unfold av; rw [mul_sum]; apply sum_congr rfl; intro x _; ring

omit [Fintype Ω] in
private theorem av_comm (s t : Finset Ω) (μ : Ω → ℝ) (f : Ω → Ω → ℝ) :
    av s μ (fun x => av t μ (f x)) = av t μ (fun y => av s μ (fun x => f x y)) := by
  unfold av; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _; ring

omit [Fintype Ω] in
private theorem av_nonneg (s : Finset Ω) {μ f : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ av s μ f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

private theorem av_sub (s : Finset Ω) {μ f : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) :
    av s μ f ≤ av univ μ f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hμ x) (hf x))

private def gram (μ : Ω → ℝ) (K : Ω → Ω → ℝ) (x z : Ω) :=
  av univ μ fun y => K x y * K z y

/-- Four independently drawn labels on distinct cycle vertices, integrated in opposite-pair
order. The kernel is the conditional mean of each signed edge. -/
def cycleMoment (μ : Ω → ℝ) (K : Ω → Ω → ℝ) :=
  av univ μ fun x => av univ μ fun z => av univ μ fun y => av univ μ fun t =>
    (K x y * K y z) * (K z t * K t x)

private theorem cycle_gram (μ : Ω → ℝ) (K : Ω → Ω → ℝ) (hs : ∀ x y, K x y = K y x) :
    cycleMoment μ K = av univ μ (fun x => av univ μ (fun z => gram μ K x z ^ 2)) := by
  unfold cycleMoment
  congr 1; funext x; congr 1; funext z
  simp_rw [av_mul]
  simp only [gram,sq]
  have left (y : Ω) : K x y * K y z = K x y * K z y := by rw [hs y z]
  have right (t : Ω) : K z t * K t x = K x t * K z t := by rw [hs t x,mul_comm]
  simp_rw [left,right]
  conv_lhs => arg 3; intro y; rw [mul_comm]
  rw [av_mul]

private theorem gram_mass (s : Finset Ω) (μ : Ω → ℝ) (K : Ω → Ω → ℝ) :
    av s μ (fun x => av s μ (gram μ K x)) =
      av univ μ (fun y => (av s μ (fun x => K x y))^2) := by
  unfold gram
  have swap (x : Ω) := av_comm s univ μ (fun z y => K x y * K z y)
  simp_rw [swap]
  rw [av_comm]
  congr 1; funext y
  simp_rw [av_mul]
  conv_lhs => arg 3; intro x; rw [mul_comm]
  rw [av_mul,sq]

omit [Fintype Ω] in
private theorem rect_cs (s : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : Ω → Ω → ℝ) :
    (av s μ (fun x => av s μ (f x)))^2 ≤
      (∑ x ∈ s, μ x)^2 * av s μ (fun x => av s μ (fun y => f x y^2)) := by
  let w (a : Ω × Ω) := μ a.1 * μ a.2
  have eqv (g : Ω → Ω → ℝ) :
      (∑ a ∈ s ×ˢ s, w a * g a.1 a.2) = av s μ (fun x => av s μ (g x)) := by
    rw [sum_product]; unfold av
    simp_rw [mul_sum]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring
  have mass : (∑ a ∈ s ×ˢ s, w a) = (∑ x ∈ s, μ x)^2 := by rw [sum_product,sq,sum_mul_sum]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (s ×ˢ s)
    (f := w) (g := fun a => w a * (f a.1 a.2)^2) (r := fun a => w a * f a.1 a.2)
    (fun a _ => mul_nonneg (hμ a.1) (hμ a.2))
    (fun a _ => mul_nonneg (mul_nonneg (hμ a.1) (hμ a.2)) (sq_nonneg _))
    (fun a _ => by rw [mul_pow]; ring_nf; exact le_rfl)
  simpa only [mass, eqv f, eqv (fun x y => f x y ^ 2)] using h

private theorem cell_bound (s : Finset Ω) (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (K : Ω → Ω → ℝ) (hK : ∀ x ∈ s, ∀ y ∈ s, K x y = -1) :
    (∑ x ∈ s, μ x)^4 ≤ av s μ (fun x => av s μ (fun z => (gram μ K x z)^2)) := by
  let p := ∑ x ∈ s, μ x
  have hp : 0 ≤ p := sum_nonneg fun x _ => hμ x
  have hf (y : Ω) (hy : y ∈ s) : av s μ (fun x => K x y) = -p := by
    unfold av p; rw [← sum_neg_distrib]; apply sum_congr rfl; intro x hx; change μ x * K x y = _; rw [hK x hx y hy]; ring
  have hm : p^3 ≤ av s μ (fun x => av s μ (gram μ K x)) := by
    rw [gram_mass]
    calc
      p^3 = av s μ (fun y => (av s μ (fun x => K x y))^2) := by
        unfold av; change p^3 = ∑ y ∈ s, μ y * (av s μ (fun x => K x y))^2
        trans ∑ y ∈ s, μ y * p^2
        · rw [← sum_mul]; change p^3 = p*p^2; ring
        · apply sum_congr rfl; intro y hy; rw [hf y hy]; ring
      _ ≤ _ := av_sub s hμ fun _ => sq_nonneg _
  by_cases hz : p=0
  · change p^4 ≤ _; rw [hz,zero_pow (by decide : 4 ≠ 0)]
    exact av_nonneg s hμ fun _ => av_nonneg s hμ fun _ => sq_nonneg _
  apply (mul_le_mul_iff_right₀ (pow_pos (lt_of_le_of_ne hp (Ne.symm hz)) 2)).mp
  calc
    _ = (p^3)^2 := by change p^2*p^4 = _; ring
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hp _) hm _
    _ ≤ _ := rect_cs s μ hμ (gram μ K)

/-- For every finite label law, including unequal and zero atom weights,
and every symmetric kernel equal to -1 inside the k color classes, the
expected signed four-cycle is at least k⁻³. -/
theorem finite_kernel {k : ℕ} (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (label : Ω → Fin k) (K : Ω → Ω → ℝ) (hs : ∀ x y, K x y = K y x)
    (hin : ∀ x y, label x = label y → K x y = -1) :
    1/(k:ℝ)^3 ≤ cycleMoment μ K := by
  classical
  let cell (i : Fin k) := univ.filter (fun x => label x = i)
  have fib (g : Ω → ℝ) : (∑ i, ∑ x ∈ cell i, g x) = ∑ x, g x :=
    sum_fiberwise_of_maps_to (fun x _ => mem_univ (label x)) g
  let p (i : Fin k) := ∑ x ∈ cell i, μ x
  have low := mass_fourth p (fun _ => sum_nonneg fun x _ => hμ x) ((fib μ).trans h1)
  rw [cycle_gram μ K hs]
  apply low.trans
  calc
    _ ≤ ∑ i, av (cell i) μ (fun x => av (cell i) μ (fun z => gram μ K x z^2)) :=
      sum_le_sum fun i _ => cell_bound (cell i) μ hμ K (fun x hx y hy => hin x y
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    _ ≤ ∑ i, av (cell i) μ (fun x => av univ μ (fun z => gram μ K x z^2)) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro x _
      exact mul_le_mul_of_nonneg_left (av_sub (cell i) hμ (fun _ => sq_nonneg _)) (hμ x)
    _ = _ := fib _

end FiniteKernel

end PlantedColoring.FourCycle
