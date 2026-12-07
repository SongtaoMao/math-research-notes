import CliqueSearch.FourierTruncationTail
import CliqueSearch.Conditional

/-! Fourier truncation of a nonnegative linear combination of clique indicators. -/

namespace CliqueSearch.FourierTruncation
open BiasedCube
open scoped BigOperators
noncomputable section

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

/-- Walsh coefficients after the common clique normalization has been absorbed
in the nonnegative weights. On a single clique they are constant on its powerset. -/
def amplitude (edges : I → Finset E) (w : I → ℝ) (A : Finset E) : ℝ :=
  ∑ i, if A ⊆ edges i then w i else 0

omit [Fintype E] in
private theorem sum_pairs (B : Finset (Finset E)) (edges : I → Finset E) (w : I → ℝ) :
    ∑ A ∈ B, (amplitude edges w A)^2 =
      ∑ i, ∑ j, (w i * w j) * ((B.filter (fun A => A ⊆ edges i ∩ edges j)).card : ℝ) := by
  classical
  unfold amplitude
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hterm (A : Finset E) :
      (if A ⊆ edges j then w j else 0) * (if A ⊆ edges i then w i else 0) =
      if A ⊆ edges i ∩ edges j then w i * w j else 0 := by
    simp only [Finset.subset_inter_iff]
    split_ifs <;> simp_all [mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, mul_comm]

theorem amplitude_tail_le (edges : I → Finset E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D t : ℕ) (ht : 0 < t) (hc : ∀ i, (edges i).card ≤ t)
    (hD : (t:ℝ)/2 ≤ D) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset E => D < A.card), (amplitude edges w A)^2 ≤
      Real.exp (-2 * ((D:ℝ) - t/2)^2 / t) * ∑ A, (amplitude edges w A)^2 := by
  classical
  rw [sum_pairs, sum_pairs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let S := edges i ∩ edges j
  have hsmall : (Finset.univ.filter (fun A : Finset E => D < A.card)).filter
        (fun A => A ⊆ edges i ∩ edges j) = S.powerset.filter (fun A => D < A.card) := by
    ext A; simp [S, and_comm]
  have hall : Finset.univ.filter (fun A : Finset E => A ⊆ edges i ∩ edges j) = S.powerset := by
    ext A; simp [S]
  rw [hsmall,hall,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have h := subset_tail S D t ht ((Finset.card_le_card Finset.inter_subset_left).trans (hc i)) hD
  calc
    _ ≤ (w i*w j) * _ := mul_le_mul_of_nonneg_left h (mul_nonneg (hw _) (hw _))
    _ = _ := by ring

/-- Evaluating the Walsh series and discarding terms above a given degree. -/
def walsh (a : Finset E → ℝ) (x : E → Bool) :=
  ∑ A, a A * character (1/2) A x

def cutoff (D : ℕ) (a : Finset E → ℝ) (A : Finset E) : ℝ :=
  if A.card ≤ D then a A else 0

theorem walsh_energy (a : Finset E → ℝ) :
    mean (1/2) (fun x => (walsh a x)^2) = ∑ A, (a A)^2 := by
  simp only [pow_two]
  rw [parseval (by norm_num) (by norm_num)]
  have term (S : Finset E) : coeff (1/2) (walsh a) S = a S :=
    coeff_synthesis (by norm_num) (by norm_num) a S
  simp_rw [term]

theorem truncation_error (a : Finset E → ℝ) (D : ℕ) :
    mean (1/2) (fun x => (walsh a x - walsh (cutoff D a) x)^2) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset E => D < A.card), (a A)^2 := by
  classical
  have hsub (x) : walsh a x - walsh (cutoff D a) x =
      walsh (fun A => if D < A.card then a A else 0) x := by
    unfold walsh
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hd : A.card ≤ D <;> simp [cutoff, Nat.not_lt.mpr, *]
  simp_rw [hsub]
  rw [walsh_energy,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  split_ifs <;> simp

theorem walsh_error_le (edges : I → Finset E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D t : ℕ) (ht : 0 < t) (hc : ∀ i, (edges i).card ≤ t)
    (hD : (t:ℝ)/2 ≤ D) :
    let a := amplitude edges w
    mean (1/2) (fun x => (walsh a x - walsh (cutoff D a) x)^2) ≤
      Real.exp (-2 * ((D:ℝ) - t/2)^2 / t) * mean (1/2) (fun x => (walsh a x)^2) := by
  dsimp only
  rw [truncation_error,walsh_energy]
  exact amplitude_tail_le edges w hw D t ht hc hD

end
end CliqueSearch.FourierTruncation
