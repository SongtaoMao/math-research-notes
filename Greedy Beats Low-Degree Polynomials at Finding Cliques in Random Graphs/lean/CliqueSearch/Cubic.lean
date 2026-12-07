import CliqueSearch.MaskedGraph
import CliqueSearch.GraphPosterior

/-! From the estimates on row means to the number of large score coordinates. -/
noncomputable section
open scoped BigOperators
namespace CliqueSearch
open BiasedCube

def scoreMass {n : ℕ} (p b : ℝ) (f : Graph n → Point n) (i : Fin n) : ℝ :=
  mean p (fun x => if b ≤ f (graphOfBits x) i then 1 else 0)

private theorem mean_finset {E V : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (S : Finset V) (v : V → (E → Bool) → ℝ) :
    mean p (fun x => ∑ i ∈ S, v i x) = ∑ i ∈ S, mean p (v i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem energy_nonnegative {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (e : E) (v : (E → Bool) → ℝ) :
    0 ≤ edgeInfluence p e v := by
  have h := expect_le hp h1 (fun x => sq_nonneg (delta e v x))
  rw [mean_constant] at h
  exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h1)) h

theorem offCharge_nonneg' {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (f : Graph n → Point n) (i : Fin n) : 0 ≤ offCharge p f i :=
  Finset.sum_nonneg fun e _ => energy_nonnegative hp h1 e _

/-- Each surviving vertex counts once, with probability θ. -/
theorem masked_score_count {n : ℕ} {p b : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hb : 0 < b) (θ : ℝ) (f : Graph n → Point n) :
    mean θ (fun m => mean p (fun y => ∑ i, scoreMass p b (maskedScore m y f) i)) =
      θ * ∑ i, scoreMass p b f i := by
  have hemi (m : Fin n → Bool) (i : Fin n) :
      mean p (fun y => scoreMass p b (maskedScore m y f) i) =
      if m i then scoreMass p b f i else 0 := by
    by_cases h : m i = true
    · simp only [scoreMass,maskedScore_bits,h,↓reduceIte]
      exact mean_retain hp h1 (interiorEdges m)
        (fun z => if b ≤ f (graphOfBits z) i then (1:ℝ) else 0)
    · simp [scoreMass,maskedScore_bits,h,not_le.mpr hb,mean_constant]
  simp_rw [expect_finsum,hemi]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa using mask_all θ {i} (scoreMass p b f i)

/-- The mean over the exterior leaves precisely the influences whose three
distinct vertices are in the mask. -/
theorem masked_off_charge {n : ℕ} {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (θ : ℝ) (f : Graph n → Point n) :
    mean θ (fun m => mean p (fun y => ∑ i, offCharge p (maskedScore m y f) i)) =
      θ^3 * ∑ i, offCharge p f i := by
  let c := fun (i : Fin n) (e : Edge n) => edgeInfluence p e (fun x => f (graphOfBits x) i)
  have hemi (m : Fin n → Bool) (i : Fin n) (e : Edge n) :
      mean p (fun y => edgeInfluence p e (fun x => maskedScore m y f (graphOfBits x) i)) =
        if m i = true ∧ e ∈ interiorEdges m then c i e else 0 := by
    by_cases h : m i = true
    · simpa [maskedScore_bits,h,c] using mean_frozen_edge hp h1 (interiorEdges m) e
        (fun x => f (graphOfBits x) i)
    · simp [maskedScore_bits,h,edgeInfluence,delta,mean_constant]
  have charge (m : Fin n → Bool) :
      mean p (fun y => ∑ i, offCharge p (maskedScore m y f) i) =
        ∑ i, ∑ e ∈ activeEdges i m, c i e := by
    rw [expect_finsum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [offCharge,mean_finset,hemi]
    simp only [activeEdges,Finset.sum_filter,Finset.sum_sdiff_eq_sub,
      Finset.subset_univ,incidentEdges]
    -- All three vertices must be present and i must lie off the edge.
    classical
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : i ∈ e.1 <;> by_cases hi : m i = true <;>
      by_cases he : e ∈ interiorEdges m <;>
      simp_all [interiorEdges,Sym2.mem_toFinset]
  simp_rw [charge]
  rw [mask_charge]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp [incidentEdges,Sym2.mem_toFinset]

/-- A high score either has a high row mean or contributes to conditional variance. -/
theorem scoreMass_le_posteriorMass {n : ℕ} {p a b : ℝ} (hp : 0 < p)
    (h1 : p < 1) (hab : a < b) (f : Graph n → Point n) (i : Fin n) :
    scoreMass p b f i ≤ posteriorMass p a f i + offCharge p f i / (b-a)^2 := by
  let v := fun x : Edge n → Bool => f (graphOfBits x) i
  let h := revealed p (incidentEdges i) v
  have he : mean p (fun x => if b ≤ v x then (1:ℝ) else 0) ≤
      mean p (fun x => (if a ≤ h x then (1:ℝ) else 0) + (v x - h x)^2/(b-a)^2) :=
    expect_le hp.le h1.le (fun x => threshold_loss (g := v x) (h := h x) hab)
  have hd : 0 ≤ (b-a)^2 := sq_nonneg _
  have hres : mean p (fun x => (v x - h x)^2) ≤ offCharge p f i :=
    residual_variance_le hp h1 (incidentEdges i) v
  have hsplit : mean p (fun x => (if a ≤ h x then (1:ℝ) else 0) + (v x - h x)^2/(b-a)^2) =
      posteriorMass p a f i + mean p (fun x => (v x - h x)^2)/(b-a)^2 := by
    simp [mean,mul_add,Finset.sum_add_distrib,← Finset.sum_div,← mul_div_assoc,
      posteriorMass,posteriorEvent,event,bit,h,v]
  rw [hsplit] at he
  exact he.trans (add_le_add_right (div_le_div_of_nonneg_right hres hd) _)


private theorem mean_affine {E : Type*} [Fintype E] [DecidableEq E] (p A B : ℝ)
    (v : (E → Bool) → ℝ) :
    mean p (fun x => A+B*v x) = A+B*mean p v := by
  calc
    _ = mean p (fun _ : E → Bool => A) + mean p (fun x => B*v x) := by
      simp only [mean,mul_add,Finset.sum_add_distrib]
    _ = _ := by rw [mean_constant,expect_mul]

private theorem cube_root_le {x : ℝ} (hx : 0 ≤ x) : x^(1/3:ℝ) ≤ 1+x := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h (by norm_num : 0 ≤ (1/3:ℝ))]
  · linarith [Real.rpow_le_self_of_one_le h (by norm_num : (1/3:ℝ) ≤ 1)]

/-- Restrict the scores with a Bernoulli vertex mask of density
(1+J)^(-1/3), apply the posterior estimate conditionally, then average. -/
theorem fixed_seed_cubic_of_posterior {p a b C : ℝ}
    (hp : 0 < p) (h1 : p < 1) (hapos : 0 < a) (hab : a < b) (hC : 0 ≤ C)
    (posterior : ∀ (n k : ℕ) (f : Graph n → Point n), (∀ G, f G ∈ cappedHull G k) →
      ∑ i, posteriorMass p a f i ≤ C*(1+(∑ i, offCharge p f i)^(1/3:ℝ))) :
    ∀ (n k : ℕ) (f : Graph n → Point n), (∀ G, f G ∈ cappedHull G k) →
      ∑ i, scoreMass p b f i ≤ (3*C + 1/(b-a)^2) * (1+∑ i, offCharge p f i)^(1/3:ℝ) := by
  intro n k f hf
  let J := ∑ i, offCharge p f i
  let root := (1+J)^(1/3:ℝ)
  let θ := root⁻¹
  let B := C+1/(b-a)^2
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ => offCharge_nonneg' hp.le h1.le f i
  have hr1 : 1 ≤ root := Real.one_le_rpow (by dsimp [J] at *; linarith) (by norm_num)
  have hrpos : 0 < root := lt_of_lt_of_le zero_lt_one hr1
  have ht : 0 ≤ θ := inv_nonneg.mpr hrpos.le
  have ht1 : θ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hB : 0 ≤ B := add_nonneg hC (by positivity)
  have hr3 : root ^ 3 = 1+J := by
    dsimp only [root]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 1+J)]
    norm_num
  have hsmall : θ^3 * J ≤ 1 := by
    change root⁻¹^3*J ≤ 1
    rw [inv_pow, hr3, ← div_eq_inv_mul, div_le_one (by linarith)]
    linarith
  have each (m : Fin n → Bool) (y : Edge n → Bool) :
      (∑ i, scoreMass p b (maskedScore m y f) i) ≤
        2*C + B*(∑ i, offCharge p (maskedScore m y f) i) := by
    let g := maskedScore m y f
    change ∑ i, scoreMass p b g i ≤ _
    have hsg : ∑ i, scoreMass p b g i ≤
        (∑ i, posteriorMass p a g i) + (∑ i, offCharge p g i)/(b-a)^2 := by
      simpa only [Finset.sum_add_distrib,← Finset.sum_div] using
        Finset.sum_le_sum (s := Finset.univ)
          (fun (i : Fin n) _ => scoreMass_le_posteriorMass hp h1 hab g i)
    have hg := posterior n k g (maskedScore_mem m y f hf)
    have hnon := Finset.sum_nonneg (s := Finset.univ)
      (fun (i : Fin n) _ => offCharge_nonneg' hp.le h1.le g i)
    have hc := mul_le_mul_of_nonneg_left (cube_root_le hnon) hC
    change ∑ i, scoreMass p b g i ≤ 2*C + (C+1/(b-a)^2)*(∑ i, offCharge p g i)
    simp only [div_eq_mul_inv] at hsg ⊢
    linarith only [hsg,hg,hc]
  have havg := expect_le ht ht1 (fun m => expect_le hp.le h1.le (each m))
  rw [masked_score_count hp h1 (hapos.trans hab)] at havg
  simp_rw [mean_affine] at havg
  rw [masked_off_charge hp h1] at havg
  have hmul : θ * (∑ i, scoreMass p b f i) ≤ 3*C+1/(b-a)^2 := by
    change θ * _ ≤ 2*C + B*(θ^3*J) at havg
    dsimp only [B] at havg hB ⊢
    linarith only [havg, mul_le_mul_of_nonneg_left hsmall hB]
  change ∑ i, scoreMass p b f i ≤ _*root
  exact (div_le_iff₀ hrpos).mp (by simpa [θ,div_eq_inv_mul] using hmul)

end CliqueSearch
