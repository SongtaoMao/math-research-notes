import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite Fourier analysis for the uniform graph cube. The coordinate type
can be any finite set, in particular the unordered edges of a simple graph. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.Fourier

variable {E : Type*} [Fintype E] [DecidableEq E]
abbrev Cube (E : Type*) := E → Bool

/-- Uniform expectation on the full Boolean cube. -/
def uniform (f : Cube E → ℝ) : ℝ := (∑ x, f x) / (2 : ℝ) ^ Fintype.card E

/-- A vertex-independent fair edge coordinate has signs +1 and -1. -/
def sign : Bool → ℝ | false => 1 | true => -1

/-- The character which multiplies the signs of the coordinates in S. -/
def character (S : Finset E) (x : Cube E) : ℝ :=
  ∏ e, if e ∈ S then sign (x e) else 1

@[simp] theorem character_empty (x : Cube E) : character ∅ x = 1 := by
  simp [character]

omit [Fintype E] in
private lemma single_coordinate (S T : Finset E) (e : E) :
    (∑ b : Bool, (if e ∈ S then sign b else 1) *
      (if e ∈ T then sign b else 1)) =
      (if (e ∈ S ↔ e ∈ T) then (2 : ℝ) else 0) := by
  by_cases hs : e ∈ S <;> by_cases ht : e ∈ T <;>
    norm_num [hs, ht, Fintype.univ_bool, sign]

/-- Orthogonality obtained by factoring the sum into independent coordinates. -/
theorem character_orthogonal (S T : Finset E) :
    uniform (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  classical
  unfold uniform character
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool)
    (fun e b => (if e ∈ S then sign b else 1) * (if e ∈ T then sign b else 1))]
  simp_rw [single_coordinate]
  by_cases h : S = T
  · subst T
    simp
  · rw [if_neg h]
    obtain ⟨e,he⟩ : ∃ e, ¬ (e ∈ S ↔ e ∈ T) := by
      by_contra! hh
      exact h (Finset.ext hh)
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he), zero_div]

theorem uniform_sum {ι : Type*} (I : Finset ι) (g : ι → Cube E → ℝ) :
    uniform (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, uniform (g i) := by
  classical
  unfold uniform
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem uniform_mul (c : ℝ) (f : Cube E → ℝ) :
    uniform (fun x => c * f x) = c * uniform f := by
  unfold uniform
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Weights of a genuine finite probability law on edge-sign configurations. -/
structure Law (E : Type*) [Fintype E] [DecidableEq E] where
  mass : Cube E → ℝ
  nonnegative : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def mean (P : Law E) (f : Cube E → ℝ) : ℝ := ∑ x, P.mass x * f x

def moment (P : Law E) (S : Finset E) : ℝ := mean P (character S)

/-- The density of P against the uniform law. -/
def likelihood (P : Law E) (x : Cube E) : ℝ := (2 : ℝ) ^ Fintype.card E * P.mass x

theorem likelihood_pairing (P : Law E) (f : Cube E → ℝ) :
    uniform (fun x => likelihood P x * f x) = mean P f := by
  unfold uniform likelihood mean
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  field_simp

@[simp] theorem moment_empty (P : Law E) : moment P ∅ = 1 := by
  simpa [moment, mean] using P.total

/-- An arbitrary multilinear sign polynomial with support in I. -/
def expansion (I : Finset (Finset E)) (c : Finset E → ℝ) (x : Cube E) : ℝ :=
  ∑ S ∈ I, c S * character S x

theorem mean_expansion (P : Law E) (I : Finset (Finset E)) (c : Finset E → ℝ) :
    mean P (expansion I c) = ∑ S ∈ I, c S * moment P S := by
  classical
  unfold moment mean expansion
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring

theorem expansion_character (I : Finset (Finset E)) (c : Finset E → ℝ) (T : Finset E) :
    uniform (fun x => expansion I c x * character T x) = if T ∈ I then c T else 0 := by
  classical
  unfold expansion
  simp only [Finset.sum_mul, mul_assoc]
  rw [uniform_sum]
  simp_rw [uniform_mul, character_orthogonal]
  simp

theorem expansion_norm (I : Finset (Finset E)) (c : Finset E → ℝ) :
    uniform (fun x => (expansion I c x)^2) = ∑ S ∈ I, (c S)^2 := by
  classical
  simp_rw [sq]
  conv_lhs =>
    arg 1
    intro x
    rw [show expansion I c x * expansion I c x =
      ∑ S ∈ I, c S * (expansion I c x * character S x) by
        conv_lhs => rhs; unfold expansion
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring]
  rw [uniform_sum]
  simp_rw [uniform_mul, expansion_character]
  exact Finset.sum_congr rfl fun S h => by simp [h]

/-- Tests written in low-degree Walsh coordinates cannot separate P and Q if
the nonconstant squared sign moments of P are too small. -/
theorem centered_mean_bound (P : Law E) (I : Finset (Finset E)) (c : Finset E → ℝ)
    (hI : ∅ ∉ I) :
    uniform (expansion I c) = 0 ∧
    (mean P (expansion I c))^2 ≤
      uniform (fun x => (expansion I c x)^2) * ∑ S ∈ I, (moment P S)^2 := by
  constructor
  · simpa [hI] using expansion_character I c ∅
  · rw [mean_expansion, expansion_norm]
    exact Finset.sum_mul_sq_le_sq_mul_sq I c (moment P)

/-- Degree is the number of input coordinates in a character. -/
def degreeFamily (D : ℕ) : Finset (Finset E) := Finset.univ.filter fun S => S.card ≤ D

def nonconstantFamily (D : ℕ) : Finset (Finset E) := (degreeFamily D).erase ∅

/-- The expansion below is precisely the likelihood projection: its coefficients
match those of the likelihood on the full indexed degree space. -/
def projected (P : Law E) (D : ℕ) := expansion (degreeFamily D) (moment P)

theorem projected_pairing (P : Law E) (D : ℕ) (S : Finset E) (hS : S.card ≤ D) :
    uniform (fun x => projected P D x * character S x) =
    uniform (fun x => likelihood P x * character S x) := by
  rw [likelihood_pairing]
  simp [projected, expansion_character, degreeFamily, hS, moment]

theorem projected_energy (P : Law E) (D : ℕ) :
    uniform (fun x => (projected P D x)^2) =
      1 + ∑ S ∈ nonconstantFamily D, (moment P S)^2 := by
  classical
  rw [projected, expansion_norm]
  have hm : (∅ : Finset E) ∈ degreeFamily D := by simp [degreeFamily]
  have he := Finset.sum_erase_add (degreeFamily D) (fun S => (moment P S)^2) hm
  change (∑ S ∈ nonconstantFamily D, (moment P S)^2) + (moment P ∅)^2 = _ at he
  rw [moment_empty] at he
  linarith

theorem one_le_mean_of_support (P : Law E) (property : Cube E → Prop) (f : Cube E → ℝ)
    (hsupp : ∀ x, 0 < P.mass x → property x)
    (hsound : ∀ x, property x → 1 ≤ f x) : 1 ≤ mean P f := by
  rw [← P.total]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : 0 < P.mass x
  · simpa using mul_le_mul_of_nonneg_left (hsound x (hsupp x hp)) (P.nonnegative x)
  · have hz : P.mass x = 0 := le_antisymm (le_of_not_gt hp) (P.nonnegative x)
    simp [hz]

/-- Finite quantitative obstruction to a sound centered degree-D certificate.
If its null second moment stays bounded and Fourier mass tends to zero, the
left product must eventually be less than one, contradicting this inequality. -/
theorem weak_refutation_criterion (P : Law E) (D : ℕ) (property : Cube E → Prop)
    (c : Finset E → ℝ) (hsupp : ∀ x, 0 < P.mass x → property x)
    (hsound : ∀ x, property x → 1 ≤ expansion (nonconstantFamily D) c x) :
    1 ≤ uniform (fun x => (expansion (nonconstantFamily D) c x)^2) *
      ∑ S ∈ nonconstantFamily D, (moment P S)^2 := by
  have h := one_le_mean_of_support P property _ hsupp hsound
  have hb := (centered_mean_bound P (nonconstantFamily D) c (Finset.notMem_erase _ _)).2
  exact le_trans (by nlinarith [sq_nonneg (mean P (expansion (nonconstantFamily D) c) - 1)]) hb


/-- The one-sided strong-separation criterion permits arbitrary constant term.
A witness with bounded projection norm precludes vanishing null second moment. -/
theorem strong_refutation_criterion (P : Law E) (D : ℕ) (property : Cube E → Prop)
    (c : Finset E → ℝ) (hsupp : ∀ x, 0 < P.mass x → property x)
    (hsound : ∀ x, property x → 1 ≤ expansion (degreeFamily D) c x) :
    1 ≤ uniform (fun x => (expansion (degreeFamily D) c x)^2) *
      uniform (fun x => (projected P D x)^2) := by
  have h := one_le_mean_of_support P property _ hsupp hsound
  have hsq : 1 ≤ (mean P (expansion (degreeFamily D) c))^2 := by
    nlinarith [sq_nonneg (mean P (expansion (degreeFamily D) c) - 1)]
  rw [mean_expansion] at hsq
  rw [expansion_norm, projected, expansion_norm]
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq (degreeFamily D) c (moment P))

/-- Every degree-D expansion centered by its actual uniform mean is unchanged
when the constant coefficient is erased. -/
theorem erase_constant_of_centered (D : ℕ) (c : Finset E → ℝ)
    (hcenter : uniform (expansion (degreeFamily D) c) = 0) :
    expansion (degreeFamily D) c = expansion (nonconstantFamily D) c := by
  classical
  have hmem : (∅ : Finset E) ∈ degreeFamily D := by simp [degreeFamily]
  have hc : c ∅ = 0 := by
    have h := expansion_character (degreeFamily D) c ∅
    simpa [hmem, hcenter] using h.symm
  funext x
  have h := Finset.sum_erase_add (degreeFamily D) (fun S => c S * character S x) hmem
  change expansion (nonconstantFamily D) c x + c ∅ * character ∅ x =
    expansion (degreeFamily D) c x at h
  simpa [hc] using h.symm

/-- Weak-refutation bound with the usual, semantic, null-centering hypothesis. -/
theorem centered_refutation_criterion (P : Law E) (D : ℕ) (property : Cube E → Prop)
    (c : Finset E → ℝ) (hsupp : ∀ x, 0 < P.mass x → property x)
    (hcenter : uniform (expansion (degreeFamily D) c) = 0)
    (hsound : ∀ x, property x → 1 ≤ expansion (degreeFamily D) c x) :
    1 ≤ uniform (fun x => (expansion (degreeFamily D) c x)^2) *
      ∑ S ∈ nonconstantFamily D, (moment P S)^2 := by
  rw [erase_constant_of_centered D c hcenter] at hsound ⊢
  exact weak_refutation_criterion P D property c hsupp hsound

end PlantedColoring.Fourier
