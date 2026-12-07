import CliqueSearch.GraphPosterior
import CliqueSearch.CliqueNumber
import CliqueSearch.Deletion
import CliqueSearch.HighMass
import CliqueSearch.MaskedGraph

/-! Aggregation of the posterior estimate over probability ranges. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace CliqueSearch
open BiasedCube

private theorem mean_nonnegative {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ}
    (hp : 0 ≤ p) (h1 : p ≤ 1) {v : (E → Bool) → ℝ} (hv : ∀ x, 0 ≤ v x) :
    0 ≤ mean p v := by
  simpa only [mean_constant] using expect_le hp h1 hv

private theorem sum_mean_eq {E V : Type*} [Fintype E] [DecidableEq E] (p : ℝ)
    (B : Finset V) (v : V → (E → Bool) → ℝ) :
    (∑ i ∈ B, mean p (v i)) = mean p (fun x => ∑ i ∈ B, v i x) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem posterior_nonnegative {n : ℕ} (p : unitInterval) (a : ℝ)
    (f : Graph n → Point n) (i : Fin n) : 0 ≤ posteriorMass p a f i := by
  apply mean_nonnegative p.2.1 p.2.2
  intro x
  simp [event,bit]
  split <;> norm_num

private theorem off_nonnegative {n : ℕ} (p : unitInterval)
    (f : Graph n → Point n) (i : Fin n) : 0 ≤ offCharge p f i := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) ?_
  exact mean_nonnegative p.2.1 p.2.2 (fun _ => sq_nonneg _)

/-- The mean of each nonnegative score bounds its posterior high event, since
the row mean has the same expectation as the score itself. -/
theorem posterior_clique_cap {n m : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ)<1) (a : ℝ) (f : Graph n → Point n) (hf : ∀ G, f G ∈ cappedHull G m)
    (B : Finset (Fin n)) :
    a*(∑ i ∈ B, posteriorMass p a f i) ≤
      (3/Real.log 2 + 4/(-Real.log p))*Real.log (1+(B.card:ℝ)) := by
  have hm (i : Fin n) : a * posteriorMass p a f i ≤
      mean (p:ℝ) (fun x => f (graphOfBits x) i) := by
    let v := fun x : Edge n → Bool => f (graphOfBits x) i
    let h := revealed (p:ℝ) (incidentEdges i) v
    have hh (x : Edge n → Bool) : 0 ≤ h x :=
      mean_nonnegative p.2.1 p.2.2 (fun y => hull_coord_nonneg (hf _) i)
    have ht (x : Edge n → Bool) : a*event (posteriorEvent p a f i) x ≤ h x := by
      change a * (if decide (a ≤ h x) then 1 else 0) ≤ h x
      by_cases ha : a ≤ h x <;> simp [ha,hh]
    calc
      _ = mean (p:ℝ) (fun x => a*event (posteriorEvent p a f i) x) := (expect_mul _ _ _).symm
      _ ≤ mean (p:ℝ) h := expect_le p.2.1 p.2.2 ht
      _ = mean (p:ℝ) v := by
        simpa [h,coeff,character] using coeff_revealed hp h1 (incidentEdges i) v ∅
  calc
    _ ≤ ∑ i ∈ B, mean (p:ℝ) (fun x => f (graphOfBits x) i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hm i
    _ = mean (p:ℝ) (fun x => ∑ i ∈ B, f (graphOfBits x) i) := sum_mean_eq _ _ _
    _ ≤ mean (p:ℝ) (fun x => (restrictedCliqueNum (graphOfBits x) B : ℝ)) :=
      expect_le p.2.1 p.2.2 (fun x => hull_restricted_sum (hf _) B)
    _ ≤ _ := by
      rw [← integral_eq_cube_mean p (fun G : Graph n => (restrictedCliqueNum G B : ℝ))]
      exact expected_restrictedCliqueNum p hp h1 B

/-- The small-mass case is absorbed into the leading constant, and the linear
term in the large-mass case is absorbed into the left-hand cubic. -/
theorem fixed_seed_posterior_of_local_bucket (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ)<1) (a : ℝ) (ha : 0 < a) (c C L₀ : ℝ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hL₀ : 0 < L₀)
    (hlocal : ∀ {n m : ℕ} (f : Graph n → Point n), (∀ G, f G ∈ cappedHull G m) →
      ∀ L : ℝ, L₀ ≤ L → ∀ S : Finset (Fin n),
        (∀ i ∈ S, 0 < posteriorMass p a f i ∧ L ≤ Real.log (1/posteriorMass p a f i) ∧
          Real.log (1/posteriorMass p a f i) ≤ 2*L) →
        L*(∑ i ∈ S,posteriorMass p a f i)^2 ≤
          ∑ i ∈ S, (c*offCharge p f i + C*posteriorMass p a f i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (f : Graph n → Point n),
      (∀ G, f G ∈ cappedHull G m) →
      (∑ i, posteriorMass p a f i) ≤ K*(1+(∑ i, offCharge p f i)^(1/3:ℝ)) := by
  let A : ℝ := 3/Real.log 2 + 4/(-Real.log p)
  have hA : 0 < A := by
    dsimp [A]
    have hlog : 0 < -Real.log (p:ℝ) := neg_pos.mpr (Real.log_neg hp h1)
    positivity
  let η := a/(8*A)
  have hη : 0 < η := div_pos ha (by positivity)
  let k := (9/32:ℝ)*η
  have hk : 0 < k := mul_pos (by norm_num) hη
  let R := 1+(32*A/a)^2+L₀/η+2*C/k
  let D := (2*c/k)^(1/3:ℝ)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  refine ⟨max R D, lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro n m f hf
  let u := posteriorMass p a f
  let h := offCharge p f
  let M := ∑ i, u i
  let J := ∑ i, h i
  have hu (i) : 0 ≤ u i := posterior_nonnegative _ _ _ _
  have hh (i) : 0 ≤ h i := off_nonnegative _ _ _
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun i _ => hh i)
  have hrJ : 0 ≤ J^(1/3:ℝ) := Real.rpow_nonneg hJ _
  change M ≤ max R D*(1+J^(1/3:ℝ))
  have hdiv₁ : 0 ≤ L₀/η := div_nonneg hL₀.le hη.le
  have hdiv₂ : 0 ≤ 2*C/k := by positivity
  by_cases hlarge : R ≤ M
  · have ht : L₀ ≤ η*M := by
      have h₀ : L₀/η ≤ M := by dsimp only [R] at hlarge; linarith [sq_nonneg (32*A/a)]
      linarith [(div_le_iff₀ hη).mp h₀]
    have hM : 1 ≤ M := by dsimp only [R] at hlarge; linarith [sq_nonneg (32*A/a)]
    have hbig : (32*A/a)^2 ≤ M := by dsimp only [R] at hlarge; linarith
    have has : 8*A*η ≤ a := by dsimp only [η]; field_simp; linarith
    let T := Finset.univ.filter (fun i => 0 < u i ∧ u i < Real.exp (-(η*M)))
    have hmass : 3*M/4 ≤ ∑ i ∈ T, u i := mass_below_exp Finset.univ u ha hA hη has
      (fun i _ => hu i) rfl (fun S _ => posterior_clique_cap p hp h1 a f hf S) hM hbig
    have hbound : k*M^3 ≤ ∑ i ∈ T, (c*h i+C*u i) := by
      apply cubic_of_rare_mass T (fun i => Real.log (1/u i)) u (fun i => c*h i+C*u i)
        hη (by linarith : 0 < M) hmass
      · intro i hi
        obtain ⟨hi₁,hi₂⟩ := (Finset.mem_filter.mp hi).2
        exact (log_rarity_of_lt hi₁ hi₂).le
      · intro j S hS hband
        refine hlocal f hf (2^j*(η*M)) ?_ S ?_
        · calc
            L₀ ≤ η*M := ht
            _ ≤ 2^j*(η*M) := le_mul_of_one_le_left (le_trans hL₀.le ht)
              (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
        · intro i hi
          exact ⟨(Finset.mem_filter.mp (hS hi)).2.1,hband i hi⟩
    have hsum : (∑ i ∈ T, (c*h i+C*u i)) ≤ c*J+C*M := by
      calc
        _ ≤ ∑ i, (c*h i+C*u i) := Finset.sum_le_univ_sum_of_nonneg
          (fun i => add_nonneg (mul_nonneg hc (hh i)) (mul_nonneg hC (hu i)))
        _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,J,M]
    have hCM : 2*C ≤ k*M := by
      have hld : 2*C/k ≤ M := by dsimp only [R] at hlarge; linarith [sq_nonneg (32*A/a),div_nonneg hL₀.le hη.le]
      linarith [(div_le_iff₀ hk).mp hld]
    have hM0 : 0 ≤ M := by linarith
    have absorb : 2*C*M ≤ k*M^3 := by
      have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hk.le) hM0
      have ht'' := mul_le_mul_of_nonneg_right ht' hM0
      nlinarith only [mul_le_mul_of_nonneg_right hCM hM0,ht'']
    have hcube : M^3 ≤ (2*c/k)*J := by
      have hmain := hbound.trans hsum
      rw [div_mul_eq_mul_div,le_div_iff₀ hk]
      linarith only [hmain, absorb]
    have hroot := Real.rpow_le_rpow (pow_nonneg hM0 3) hcube (by norm_num : 0 ≤ (1/3:ℝ))
    rw [← Real.rpow_natCast_mul hM0,Real.mul_rpow (by positivity : 0 ≤ 2*c/k) hJ] at hroot
    norm_num at hroot
    calc
      M ≤ D*J^(1/3:ℝ) := hroot
      _ ≤ max R D*(1+J^(1/3:ℝ)) := mul_le_mul (le_max_right _ _) (by linarith) hrJ
        (le_trans hD (le_max_right _ _))
  · exact (le_of_lt (lt_of_not_ge hlarge)).trans ((le_max_left R D).trans
      (le_mul_of_one_le_right (le_trans hR.le (le_max_left _ _)) (by linarith)))
end CliqueSearch
