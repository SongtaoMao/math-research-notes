import CliqueSearch.Hypercontractivity

/-! Edge resampling and the Fourier expression for total influence on a biased cube. -/
namespace CliqueSearch.BiasedCube
noncomputable section
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

def delta (e : E) (v : (E → Bool) → ℝ) (x : E → Bool) : ℝ :=
  v (Function.update x e true) - v (Function.update x e false)

def averageAt (p : ℝ) (e : E) (v : (E → Bool) → ℝ) (x : E → Bool) : ℝ :=
  p * v (Function.update x e true) + (1-p) * v (Function.update x e false)

def edgeInfluence (p : ℝ) (e : E) (v : (E → Bool) → ℝ) : ℝ :=
  p*(1-p) * mean p (fun x => (delta e v x)^2)

omit [Fintype E] in
private theorem character_update_of_notMem (p : ℝ) (e : E) {S : Finset E} (he : e ∉ S)
    (x : E → Bool) (b : Bool) : character p S (Function.update x e b) = character p S x := by
  unfold character
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ e := fun h => he (h ▸ hi)
  rw [Function.update_of_ne hne]

omit [Fintype E] in
private theorem character_erase (p : ℝ) {S : Finset E} {e : E} (he : e ∈ S) (x : E → Bool) :
    character p S x = character p (S.erase e) x * spin p (x e) :=
  (Finset.prod_erase_mul S _ he).symm

private theorem character_average (p : ℝ) (e : E) (S : Finset E) (x : E → Bool) :
    averageAt p e (character p S) x = if e ∈ S then 0 else character p S x := by
  unfold averageAt
  by_cases he : e ∈ S
  · simp only [if_pos he, character_erase p he, character_update_of_notMem p e
      (Finset.notMem_erase e S), Function.update_self]
    unfold spin
    simp
    ring
  · simp [he, character_update_of_notMem p e he]
    ring

private theorem spectral_difference {p : ℝ} (hp : 0 < p) (h1 : p < 1) (e : E)
    (v : (E → Bool) → ℝ) (x : E → Bool) :
    v x - averageAt p e v x =
      ∑ S : Finset E, if e ∈ S then coeff p v S * character p S x else 0 := by
  classical
  have ha : averageAt p e v x = ∑ S : Finset E, coeff p v S * averageAt p e (character p S) x := by
    unfold averageAt
    conv_lhs =>
      rw [← inversion hp h1 v (Function.update x e true),
          ← inversion hp h1 v (Function.update x e false)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [ha, ← inversion hp h1 v x, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [character_average]
  by_cases he : e ∈ S <;> simp [he]

private theorem product_difference {p : ℝ} (hp : 0 < p) (h1 : p < 1) (e : E)
    (v : (E → Bool) → ℝ) :
    mean p (fun x => v x * (v x - averageAt p e v x)) =
        ∑ S : Finset E, if e ∈ S then (coeff p v S)^2 else 0 := by
  classical
  simp only [spectral_difference hp h1, mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases he : e ∈ S
  · simp only [if_pos he, pow_two]
    calc
      _ = coeff p v S * ∑ x, atom p x * (v x * character p S x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := rfl
  · simp [he]

omit [Fintype E] in
theorem update_paste (e : E) (x : {i // i ≠ e} → Bool) (a b : Bool) :
    Function.update (paste e x a) e b = paste e x b := by
  funext i
  by_cases he : i = e
  · subst i; simp [paste]
  · simp [paste, he]

/-- The contribution of edge e to the Dirichlet form equals the coefficient
energy of sets containing e. The identity holds for every real score. -/
theorem edgeInfluence_eq {p : ℝ} (hp : 0 < p) (h1 : p < 1) (e : E) (v : (E → Bool) → ℝ) :
    edgeInfluence p e v = ∑ S : Finset E, if e ∈ S then (coeff p v S)^2 else 0 := by
  rw [← product_difference hp h1]
  unfold edgeInfluence
  rw [mean_split p e _, mean_split p e _, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [weight, delta, averageAt, update_paste]
  ring

/-- The finite-difference identity used both for degree bounds and projections. -/
theorem total_edgeInfluence_eq {p : ℝ} (hp : 0 < p) (h1 : p < 1) (v : (E → Bool) → ℝ) :
    ∑ e, edgeInfluence p e v = fourierInfluence p v := by
  classical
  simp only [edgeInfluence_eq hp h1, fourierInfluence]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp

/-- Finite-difference influence budget for the polynomial itself. -/
theorem total_edgeInfluence_le_degree {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (P : MvPolynomial E ℝ) {D : ℕ} (hD : P.totalDegree ≤ D) :
    ∑ e, edgeInfluence p e (fun x => MvPolynomial.eval (fun i => bit (x i)) P) ≤
      (D : ℝ) * mean p (fun x => (MvPolynomial.eval (fun i => bit (x i)) P)^2) := by
  rw [total_edgeInfluence_eq hp h1]
  exact fourierInfluence_le_degree hp h1 P hD

end
end CliqueSearch.BiasedCube
