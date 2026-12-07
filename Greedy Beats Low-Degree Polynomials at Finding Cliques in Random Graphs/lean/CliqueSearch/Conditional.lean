import CliqueSearch.Dirichlet

/-! Conditional variance after revealing a specified set of Boolean coordinates. -/
namespace CliqueSearch.BiasedCube
noncomputable section
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Keep the revealed bits of x and take all other bits from y. -/
def retain (B : Finset E) (x y : E → Bool) (i : E) : Bool := if i ∈ B then x i else y i

/-- Mean given the coordinates in B, evaluated on the fiber through x. -/
def revealed (p : ℝ) (B : Finset E) (f : (E → Bool) → ℝ) (x : E → Bool) : ℝ :=
  mean p fun y => f (retain B x y)

private theorem mean_product (p : ℝ) (a : E → Bool → ℝ) :
    mean p (fun x => ∏ i, a i (x i)) = ∏ i, ∑ b : Bool, weight p b * a i b := by
  rw [Fintype.prod_sum]
  simp only [mean, atom, Finset.prod_mul_distrib]

private theorem spin_moments {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    (∑ b : Bool, weight p b * spin p b) = 0 ∧
      (∑ b : Bool, weight p b * (spin p b * spin p b)) = 1 := by
  have hv := mul_pos hp (sub_pos.mpr h1)
  have hr := Real.sq_sqrt hv.le
  have hn := (Real.sqrt_pos_of_pos hv).ne'
  constructor <;> rw [Fintype.sum_bool] <;> simp [weight, spin]
  · ring
  · field_simp
    nlinarith

/-- Orthogonality of the biased characters. -/
theorem coeff_character {p : ℝ} (hp : 0 < p) (h1 : p < 1) (S T : Finset E) :
    coeff p (character p S) T = if S=T then 1 else 0 := by
  classical
  let a (i : E) (b : Bool) : ℝ :=
    (if i ∈ S then spin p b else 1) * (if i ∈ T then spin p b else 1)
  have hm : coeff p (character p S) T = ∏ i, ∑ b : Bool, weight p b * a i b := by
    rw [← mean_product]
    simp only [coeff, character, a, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  have hbit (i : E) : (∑ b : Bool, weight p b * a i b) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    have h := spin_moments hp h1
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp only [a, hs, ht, iff_self, iff_false, iff_true, not_true_eq_false,
        ↓reduceIte, mul_one, one_mul, h.1, h.2] <;> simp [weight]
  rw [hm]
  simp_rw [hbit]
  by_cases he : S=T
  · subst T; simp
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! all
      exact he (Finset.ext all)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem coeff_synthesis {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (a : Finset E → ℝ) (S : Finset E) :
    coeff p (fun x => ∑ T, a T * character p T x) S = a S := by
  classical
  calc
    _ = ∑ T : Finset E, a T * coeff p (character p T) S := by
      simp only [coeff, mean, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by simp [coeff_character hp h1]

private theorem revealed_character {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (B S : Finset E) (x : E → Bool) :
    revealed p B (character p S) x = if S ⊆ B then character p S x else 0 := by
  classical
  let a (i : E) (b : Bool) : ℝ :=
    if i ∈ S then spin p (if i ∈ B then x i else b) else 1
  have hm : revealed p B (character p S) x = ∏ i, ∑ b : Bool, weight p b * a i b := by
    rw [← mean_product]
    simp only [revealed, character, a, Fintype.prod_ite_mem, retain]
  rw [hm]
  by_cases hs : S ⊆ B
  · rw [if_pos hs]
    calc
      _ = ∏ i, (if i ∈ S then spin p (x i) else 1) := by
        apply Finset.prod_congr rfl; intro i _
        by_cases hi : i ∈ S
        · simp [a, hi, hs hi, weight]; ring
        · simp [a, hi, weight]
      _ = _ := by simp [character]
  · rw [if_neg hs]
    obtain ⟨i, hi, hB⟩ := Finset.not_subset.mp hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [a, hi, hB] using (spin_moments hp h1).1

/-- Revealing B projects onto the characters whose supports lie in B. -/
theorem revealed_expansion {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (B : Finset E) (f : (E → Bool) → ℝ) (x : E → Bool) :
    revealed p B f x =
      ∑ T : Finset E, (if T ⊆ B then coeff p f T else 0) * character p T x := by
  classical
  calc
    _ = ∑ T : Finset E, coeff p f T * revealed p B (character p T) x := by
      unfold revealed mean
      conv_lhs =>
        enter [2,y,2]
        change f (retain B x y)
        rw [← inversion hp h1 f (retain B x y)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      apply Finset.sum_congr rfl; intro T _
      rw [revealed_character hp h1]
      by_cases ht : T ⊆ B <;> simp [ht]

theorem coeff_revealed {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (B : Finset E) (f : (E → Bool) → ℝ) (S : Finset E) :
    coeff p (revealed p B f) S = if S ⊆ B then coeff p f S else 0 := by
  rw [show revealed p B f = _ from funext (revealed_expansion hp h1 B f)]
  exact coeff_synthesis hp h1 _ S

private theorem coeff_sub (p : ℝ) (f g : (E → Bool) → ℝ) (S : Finset E) :
    coeff p (fun x => f x - g x) S = coeff p f S - coeff p g S := by
  simp [coeff, mean, sub_mul, mul_sub, Finset.sum_sub_distrib]

/-- Conditional Poincaré inequality, averaged over the revealed coordinates. -/
theorem residual_variance_le {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (B : Finset E) (f : (E → Bool) → ℝ) :
    mean p (fun x => (f x - revealed p B f x)^2) ≤
      ∑ e ∈ Finset.univ \ B, edgeInfluence p e f := by
  classical
  simp only [pow_two, parseval hp h1, coeff_sub, coeff_revealed hp h1, edgeInfluence_eq hp h1]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases hs : S ⊆ B
  · simp only [if_pos hs, sub_self, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => by split <;> first | exact mul_self_nonneg _ | exact le_rfl)
  · obtain ⟨e, he, hB⟩ := Finset.not_subset.mp hs
    have he' : e ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩
    have hle := Finset.single_le_sum (f := fun e => if e ∈ S then (coeff p f S)^2 else 0)
      (fun i (_ : i ∈ Finset.univ \ B) => by split <;> positivity) he'
    simpa [he, hs, pow_two] using hle

end
end CliqueSearch.BiasedCube
