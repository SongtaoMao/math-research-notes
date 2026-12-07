import CliqueSearch.RowProbabilities
import CliqueSearch.PairCharge
import CliqueSearch.Buckets

/-! # The energy of one logarithmic range of posterior probabilities -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch
open BiasedCube

private theorem rareConstant_pos {p : ℝ} (hp : 0 < p) (h1 : p < 1) : 0 < rareConstant p := by
  unfold rareConstant
  linarith [Real.log_neg (noiseRadius_pos hp h1) (noiseRadius_lt_one hp h1), Real.exp_pos (1/4)]

private theorem conditional_log {u v q L : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq : 0 < q) (hvu : v ≤ u/q) (hr : L ≤ Real.log (1/u))
    (hL : 2+2*Real.log (1/q) ≤ L) : L/2 ≤ 1+Real.log (1/v) := by
  have h := Real.log_le_log hv hvu
  rw [Real.log_div hu.ne' hq.ne'] at h
  simp only [one_div,Real.log_inv] at hr hL ⊢
  linarith

private theorem good_pair_bound {d q L R x y u v J₁ J₂ k₁ k₂ : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hL : 0 < L) (hR : 0 ≤ R)
    (hx : 0 < x) (hy : 0 < y) (hu : x ≤ 2*u) (hv : y ≤ 2*v)
    (hpair : d^2 * u*v*(L/2) ≤ 2*R*(k₁+k₂))
    (h₁ : q*k₁ ≤ J₁) (h₂ : q*k₂ ≤ J₂) :
    L*x*y ≤ (16*R/(d^2*q))*(J₁+J₂) := by
  have hpos := mul_pos (sq_pos_of_pos hd) hq
  have hxy := mul_le_mul hu hv hy.le (hx.le.trans hu)
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
  have hxy' := mul_le_mul_of_nonneg_left hxy (mul_nonneg hL.le hpos.le)
  have hc := mul_le_mul_of_nonneg_left hpair hq.le
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hR
  nlinarith only [hxy',hc,hh]

set_option maxHeartbeats 550000 in
private theorem good_graph_pair {n m : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (a L : ℝ) (ha : 1/2<a) (hL : 0<L) (hL0 : 2+2*Real.log (1/(1-(p:ℝ))) ≤ L)
    (f : Graph n → Point n) (hf : ∀ G, f G ∈ cappedHull G m) (i j : Fin n) (hij : i≠j)
    (hi : 0<posteriorMass p a f i) (hj : 0<posteriorMass p a f j)
    (hri : L ≤ Real.log (1/posteriorMass p a f i)) (hrj : L ≤ Real.log (1/posteriorMass p a f j))
    (hgi : ¬badNeighbour p a f i j) (hgj : ¬badNeighbour p a f j i) :
    L*posteriorMass p a f i*posteriorMass p a f j ≤
      (16*rareConstant p/((2*a-1)^2*(1-(p:ℝ))))*(directedCharge p f i j + directedCharge p f j i) := by
  let e := edgeBetween i j hij
  let g := scoreOnRows (p:ℝ) e i j (fun G => f G i)
  let h := fun y x => scoreOnRows (p:ℝ) e i j (fun G => f G j) x y
  let u := mean (p:ℝ) (event (rowThreshold p a g))
  let v := mean (p:ℝ) (event (rowThreshold p a h))
  let q := 1-(p:ℝ)
  have hq : 0<q := sub_pos.mpr h1
  have hu : absentProbability p a f i e = u := first_row_probability p h1 a f i j hij
  have hv : absentProbability p a f j e = v := second_row_probability p h1 a f i j hij
  have he : edgeBetween j i hij.symm = e := Subtype.ext (Sym2.eq_swap)
  have gui : posteriorMass p a f i/2 ≤ u := by
    rw [←hu]
    exact le_of_not_gt fun hh => hgi ⟨hij,hh⟩
  have gvj : posteriorMass p a f j/2 ≤ v := by
    rw [←hv,←he]
    exact le_of_not_gt fun hh => hgj ⟨hij.symm,hh⟩
  have u0 : 0<u := by linarith
  have v0 : 0<v := by linarith
  have lui : L/2 ≤ 1+Real.log (1/u) :=
    conditional_log hi u0 hq (hu ▸ absentProbability_le p a f i e) hri hL0
  have lvj : L/2 ≤ 1+Real.log (1/v) :=
    conditional_log hj v0 hq (hv ▸ absentProbability_le p a f j e) hrj hL0
  have hpair := graph_posterior_pair p hp h1 ha (half_pos hL) i j hij f hf u0 v0 lui lvj
  exact good_pair_bound (by linarith) hq hL (rareConstant_pos hp h1).le hi hj
    (by linarith only [gui]) (by linarith only [gvj]) hpair
    (charge_second_directed p hp h1 i j hij f) (charge_first_directed p hp h1 i j hij f)

/-- The complete fixed-seed graph energy estimate in one probability range. -/
theorem local_bucket (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (a : ℝ) (ha : 1/2 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {n m : ℕ} (f : Graph n → Point n), (∀ G, f G ∈ cappedHull G m) →
      ∀ (L : ℝ), L₀ ≤ L → ∀ (S : Finset (Fin n)),
      (∀ i ∈ S, 0 < posteriorMass p a f i ∧ L ≤ Real.log (1/posteriorMass p a f i) ∧
        Real.log (1/posteriorMass p a f i) ≤ 2*L) →
      L*(∑ i ∈ S,posteriorMass p a f i)^2 ≤
        ∑ i ∈ S, (c*offCharge p f i + C*posteriorMass p a f i) := by
  classical
  let q := 1-(p:ℝ)
  have hq : 0 < q := sub_pos.mpr h1
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [p.2.1]
  let K := 16*rareConstant p/((2*a-1)^2*q)
  let γ := 1/q^2
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (rareConstant_pos hp h1).le)
    (mul_nonneg (sq_nonneg _) hq.le)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hL0 : 0 < 2+2*Real.log (1/q) := by
    rw [one_div,Real.log_inv]; linarith [Real.log_nonpos hq.le hq1]
  refine ⟨4*K,by positivity,1+32*γ,by positivity,2+2*Real.log (1/q),hL0,?_⟩
  intro n m f hf L hL S hS
  let u := posteriorMass p a f
  have hL' := hL0.trans_le hL
  have hcap (i) (hi : i ∈ S) : u i ≤ Real.exp (-L) := by
    apply (Real.log_le_iff_le_exp (hS i hi).1).mp
    have hr := (hS i hi).2.1
    simp only [one_div,Real.log_inv] at hr
    change Real.log (posteriorMass p a f i) ≤ -L
    linarith
  have hcount (i) (hi : i ∈ S) : ((S.filter (badNeighbour p a f i)).card:ℝ) ≤ 4*L*γ := by
    have hb := bad_neighbour_count p h1 a f i (hS i hi).1 S
    have hl := mul_le_mul_of_nonneg_left (hS i hi).2.2 (show 0 ≤ 2/q^2 by positivity)
    apply (hb.trans hl).trans_eq
    dsimp only [γ,q]
    ring
  have hb := bucket_cost S u (badNeighbour p a f) (directedCharge p f)
    (C:=K) hL'.le hγ hK (fun i hi => (hS i hi).1.le) hcap hcount
    (fun i _ j _ => directedCharge_nonneg p f i j) (fun i hi j hj hij gi gj =>
      good_graph_pair p hp h1 a L ha hL' hL f hf i j hij (hS i hi).1 (hS j hj).1
        (hS i hi).2.1 (hS j hj).2.1 gi gj)
  have hcharge := Finset.sum_le_sum (s:=S) (fun i _ => directedCharge_sum p f i S)
  apply hb.trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hcharge ⊢
  change 2*K*_+_ ≤ 4*K*_+_
  nlinarith only [mul_le_mul_of_nonneg_left hcharge hK]

end CliqueSearch
