import CliqueSearch.Pair

/-! # Two endpoint rows after conditioning on their common edge

The two remaining rows have independent biased Boolean coordinates.
The scores below may depend on both rows. Other edges may first be averaged
out, since the nonedge inequality is linear.
-/

namespace CliqueSearch.BiasedCube
open scoped BigOperators
noncomputable section

variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
local notation "X" => E → Bool
local notation "Y" => F → Bool

omit [DecidableEq E] in
private theorem mass_ge_zero {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (x : X) :
    0 ≤ atom p x := by
  exact Finset.prod_nonneg fun i _ => by cases x i <;> simp [weight,hp,h1]

theorem expect_le {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_ge_zero hp h1 x)

omit [Fintype E] [DecidableEq E] in
private theorem ev_nonneg (A : X → Bool) (x : X) : 0 ≤ event A x := by
  cases h : A x <;> simp [event,bit,h]

private theorem ev_mean_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (A : X → Bool) :
    0 ≤ mean p (event A) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mass_ge_zero hp h1 x) (ev_nonneg A x)

private theorem expect_diff (p : ℝ) (f g : X → ℝ) :
    mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

private theorem expect_sum (p : ℝ) (f g : X → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem expect_mul (p c : ℝ) (f : X → ℝ) :
    mean p (fun x => c * f x) = c * mean p f := by
  simp only [mean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem expect_swap (p : ℝ) (f : X → Y → ℝ) :
    mean p (fun x => mean p (f x)) = mean p (fun y => mean p (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intros
  apply Finset.sum_congr rfl
  intros
  ring

/-- The covariance term at one endpoint of a missing edge. -/
def rowCost (p : ℝ) (A : X → Bool) (B : Y → Bool) (g : X → Y → ℝ) : ℝ :=
  mean p (fun x => -event A x * covariance p (g x) (event B))

def rowInfluence (p : ℝ) (g : X → Y → ℝ) : ℝ :=
  mean p (fun x => fourierInfluence p (g x))

private theorem nonneg_fourier (p : ℝ) (g : X → ℝ) : 0 ≤ fourierInfluence p g :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem nonneg_inverse (p : ℝ) (g : X → ℝ) : 0 ≤ inverseEnergy p g :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Squared form of the one-sided pair cost in the posterior proof. -/
theorem rowCost_sq_le {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (A : X → Bool) (B : Y → Bool) (g : X → Y → ℝ) :
    rowCost p A B g ^ 2 ≤ mean p (event A) * (inverseEnergy p (event B) * rowInfluence p g) := by
  exact restricted_row_covariance_sq_le hp h1 (atom p) (mass_ge_zero hp.le h1.le)
    A (event B) g

private def both (p : ℝ) (A : X → Bool) (B : Y → Bool) (g : X → Y → ℝ) :=
  mean p (fun x => mean p (fun y => event A x * event B y * g x y))

private theorem cost_identity (p : ℝ) (A : X → Bool) (B : Y → Bool) (g : X → Y → ℝ) :
    rowCost p A B g =
      mean p (event B) * mean p (fun x => event A x * mean p (g x)) - both p A B g := by
  rw [rowCost, both, ← expect_mul, ← expect_diff]
  congr 1
  funext x
  rw [covariance]
  have h : (fun y => event A x * event B y * g x y) =
      fun y => event A x * (g x y * event B y) := by funext y; ring
  rw [h,expect_mul]
  ring

private theorem high_mean {a p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (A : X → Bool) (g : X → Y → ℝ) (h : ∀ x, A x = true → a ≤ mean p (g x)) :
    a * mean p (event A) ≤ mean p (fun x => event A x * mean p (g x)) := by
  rw [← expect_mul]
  apply expect_le hp h1
  intro x
  cases he : A x <;> simp [event,bit,he,h x]

/-- Once the common edge is absent, two high posterior means force a
covariance at one of the two endpoints. -/
theorem nonedge_row_cost {a p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (A : X → Bool) (B : Y → Bool) (g : X → Y → ℝ) (h : Y → X → ℝ)
    (ha : ∀ x, A x = true → a ≤ mean p (g x))
    (hb : ∀ y, B y = true → a ≤ mean p (h y))
    (hn : ∀ x y, g x y + h y x ≤ 1) :
    (2*a-1) * mean p (event A) * mean p (event B) ≤ rowCost p A B g + rowCost p B A h := by
  have hi := mul_le_mul_of_nonneg_left (high_mean hp h1 A g ha) (ev_mean_nonneg hp h1 B)
  have hj := mul_le_mul_of_nonneg_left (high_mean hp h1 B h hb) (ev_mean_nonneg hp h1 A)
  have hs : both p B A h = mean p (fun x => mean p (fun y => event B y * event A x * h y x)) :=
    expect_swap _ _
  have hex : both p A B g + both p B A h ≤ mean p (event A) * mean p (event B) := by
    rw [both,hs,←expect_sum,mul_comm,←expect_mul]
    apply expect_le hp h1
    intro x
    rw [←expect_sum,mul_comm,←expect_mul]
    apply expect_le hp h1
    intro y
    have hn' := mul_le_mul_of_nonneg_left (hn x y) (mul_nonneg (ev_nonneg A x) (ev_nonneg B y))
    linarith only [hn']
  rw [cost_identity,cost_identity]
  linarith only [hi,hj,hex]

private theorem rowInfluence_ge_zero {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (g : X → Y → ℝ) :
    0 ≤ rowInfluence p g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mass_ge_zero hp h1 x) (nonneg_fourier p (g x))

private theorem log_inverse_le {p L : ℝ} (hp : 0 < p) (h1 : p < 1) (hL : 0 < L)
    (B : Y → Bool) (hv : 0 < mean p (event B))
    (hlog : L ≤ 1 + Real.log (1 / mean p (event B))) :
    L * inverseEnergy p (event B) ≤ rareConstant p * mean p (event B) := calc
  _ ≤ (1 + Real.log (1 / mean p (event B))) * inverseEnergy p (event B) :=
    mul_le_mul_of_nonneg_right hlog (nonneg_inverse p (event B))
  _ ≤ _ := by
    rw [mul_comm]
    exact (le_div_iff₀ (hL.trans_le hlog)).mp (inverseEnergy_event_le hp h1 B hv)

/-- Pair energy inequality. A lower bound on both logarithms produces
the additional factor L for pairs of rare endpoint events. -/
theorem nonedge_pair_energy {p a L : ℝ} (hp : 0 < p) (h1 : p < 1)
    (ha : 1/2 < a) (hL : 0 < L) (A : X → Bool) (B : Y → Bool)
    (g : X → Y → ℝ) (h : Y → X → ℝ)
    (hA : ∀ x, A x = true → a ≤ mean p (g x))
    (hB : ∀ y, B y = true → a ≤ mean p (h y))
    (hn : ∀ x y, g x y + h y x ≤ 1)
    (hu : 0 < mean p (event A)) (hv : 0 < mean p (event B))
    (hLu : L ≤ 1 + Real.log (1 / mean p (event A)))
    (hLv : L ≤ 1 + Real.log (1 / mean p (event B))) :
    (2*a-1)^2 * mean p (event A) * mean p (event B) * L ≤
      2 * rareConstant p * (rowInfluence p g + rowInfluence p h) := by
  have hc := good_pair_energy (d := 2*a-1) (L := L) (C := rareConstant p)
    (x := 2*mean p (event A)) (y := 2*mean p (event B))
    (by linarith) hL hu hv (by positivity) le_rfl le_rfl
    (rowInfluence_ge_zero hp.le h1.le g) (rowInfluence_ge_zero hp.le h1.le h)
    (log_inverse_le hp h1 hL A hu hLu) (log_inverse_le hp h1 hL B hv hLv)
    (by simpa only [mul_assoc] using rowCost_sq_le hp h1 A B g)
    (by simpa only [mul_assoc] using rowCost_sq_le hp h1 B A h)
    (nonedge_row_cost hp.le h1.le A B g h hA hB hn)
  linarith only [hc]

private theorem square_mean_le {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (f : X → ℝ) :
    (mean p f)^2 ≤ mean p (fun x => (f x)^2) := by
  have ht : ∑ x : X, atom p x = 1 := by simpa [mean] using mean_one (E:=E) p
  unfold mean
  calc
    _ ≤ (∑ x : X, atom p x) * ∑ x, atom p x * (f x)^2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun x _ => mass_ge_zero hp h1 x
      · exact fun x _ => mul_nonneg (mass_ge_zero hp h1 x) (sq_nonneg _)
      · intro x _
        exact le_of_eq (by ring)
    _ = _ := by rw [ht,one_mul]

theorem expect_finsum {K : Type*} [Fintype K] (p : ℝ) (f : K → X → ℝ) :
    mean p (fun x => ∑ k, f k x) = ∑ k, mean p (f k) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Averaging the exterior edges cannot increase the Dirichlet energy of an endpoint row. -/
theorem row_energy_of_average {p : ℝ} (hp : 0 < p) (h1 : p < 1) (f : X → Y → ℝ) :
    fourierInfluence p (fun x => mean p (f x)) ≤
      mean p (fun y => ∑ e : E, edgeInfluence p e (fun x => f x y)) := by
  rw [←total_edgeInfluence_eq hp h1,expect_finsum]
  apply Finset.sum_le_sum
  intro e _
  have hd (x : X) : delta e (fun x => mean p (f x)) x =
      mean p (fun y => delta e (fun x => f x y) x) :=
    (expect_diff p _ _).symm
  unfold edgeInfluence
  simp_rw [hd]
  rw [expect_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le (sub_pos.mpr h1).le)
  rw [←expect_swap]
  exact expect_le hp.le h1.le fun x => square_mean_le hp.le h1.le _

end
end CliqueSearch.BiasedCube
