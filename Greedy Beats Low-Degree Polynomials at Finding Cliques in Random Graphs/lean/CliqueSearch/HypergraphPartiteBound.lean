import CliqueSearch.HypergraphUniformBound
import Mathlib.Algebra.Order.Floor.Semiring

/-! The balanced lower bound. Test just over half the desired vertices in
each part. If this size is too large for the deterministic label set, the
other vertices incur the energy cost. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube Classical
open scoped BigOperators

theorem partLabels_card_le {I V : Type*} [Fintype V] [DecidableEq I] [DecidableEq V]
    (B : Finset (I × V)) (i : I) : (partLabels B i).card ≤ B.card := by
  let incl : V ↪ I × V := ⟨Prod.mk i,fun _ _ h => (Prod.mk.inj h).2⟩
  have h : (partLabels B i).map incl ⊆ B := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp hv).2
  simpa only [Finset.card_map] using Finset.card_le_card h

/-- In the partite model the logarithmic first moment threshold comes from
the product of the quotas. -/
theorem balanced_first_moment_exp {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}
    (B : Finset (Fin r × V)) (k t : Fin r → ℕ) (κ q : ℝ)
    (hκ : 0 < κ) (hq : 0 < q) (hq' : q < 1) (hs : ∑ i, k i = s)
    (ht : ∀ i, t i ≤ k i) (hmin : ∀ i, κ*(s:ℝ)/2 ≤ t i) (hr : 0 < r)
    (h : 1+Real.log (2+B.card) ≤ ((κ/2)^r*(-Real.log q))*(s:ℝ)^(r-1)) :
    (∏ i, ((partLabels B i).card.choose (t i) : ℝ))*q^(∏ i,t i) ≤ Real.exp (-(s:ℝ)) := by
  have hcount : (∏ i, ((partLabels B i).card.choose (t i) : ℝ)) ≤ (2+(B.card:ℝ))^s := by
    rw [← hs, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
    calc
      _ ≤ ((partLabels B i).card:ℝ)^t i := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ (2+(B.card:ℝ))^t i := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by have := (show ((partLabels B i).card:ℝ) ≤ B.card by exact_mod_cast partLabels_card_le B i); linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)]) (ht i)
  have he : ((κ/2)*(s:ℝ))^r ≤ (∏ i,t i : ℕ) := by
    have hi := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
      (f := fun _ => (κ/2)*(s:ℝ)) (g := fun i => (t i:ℝ))
      (fun _ _ => by positivity) (fun i _ => by linarith [hmin i])
    simpa [Nat.cast_prod] using hi
  have hq₀ := neg_nonneg.mpr (Real.log_neg hq hq').le
  have hpos := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s : (0:ℝ) ≤ _)
  rw [mul_assoc ((κ/2)^r*(-Real.log q)),←pow_succ,Nat.sub_add_cancel hr] at hpos
  rw [mul_pow] at he
  have hcut : (s:ℝ)*(1+Real.log (2+B.card)) ≤ (-Real.log q)*(∏ i,t i : ℕ) := by
    nlinarith only [hpos,mul_le_mul_of_nonneg_left he hq₀]
  calc
    _ ≤ (2+(B.card:ℝ))^s*q^(∏ i,t i) := mul_le_mul_of_nonneg_right hcount (pow_nonneg hq.le _)
    _ = Real.exp ((s:ℝ)*Real.log (2+B.card)+(∏ i,t i : ℕ)*Real.log q) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity),Real.exp_log hq]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem partite_size_le_energy {V : Type*} [Fintype V] (r s : ℕ) (p : unitInterval)
    (k : Fin r → ℕ) (hs : ∑ i,k i = s) (f : Fin r × V → ((Fin r → V) → Bool) → ℝ) :
    (s:ℝ)*(edgeLaw (Fin r → V) p).real (partiteSuccess k f) ≤
      ∑ a, ∫ g,f a g^2 ∂edgeLaw (Fin r → V) p := by
  classical
  let μ := edgeLaw (Fin r → V) p
  let A := partiteSuccess k f
  have point (g) : A.indicator (fun _ => (s:ℝ)) g ≤ ∑ a,f a g^2 := by
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg]
      obtain ⟨S,hS,_,hf⟩ := hg
      rw [← hs,Nat.cast_sum,Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro i _
      calc
        (k i:ℝ) = ∑ _v ∈ S i,(1:ℝ) := by simp [hS]
        _ ≤ ∑ v ∈ S i,f (i,v) g^2 := Finset.sum_le_sum fun v hv => one_le_pow₀ (hf i v hv)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    · rw [Set.indicator_of_notMem hg]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite point
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_comm,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at h
  exact h

theorem partite_fixed_degree_bound (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] (s D : ℕ) (k : Fin r → ℕ)
      (_hs : ∑ i,k i = s) (_hk : ∀ i, κ*(s:ℝ) ≤ k i)
      (P : Fin r × V → MvPolynomial (Fin r → V) ℝ) (_hd : ∀ i,(P i).totalDegree ≤ D),
      let f := fun a (g : (Fin r → V) → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P a)
      let W := ∑ a, ∫ g,f a g^2 ∂edgeLaw (Fin r → V) p
      (s:ℝ)*(edgeLaw (Fin r → V) p).real (partiteSuccess k f) ≤
        K*(1+(Real.log (2+W))^(((r-1:ℕ):ℝ)⁻¹)+((D:ℝ)*W)^((r:ℝ)⁻¹)) := by
  classical
  let A := (noiseRadius p)⁻¹^4
  let q := 1-(p:ℝ)
  let β := ((r-1:ℕ):ℝ)⁻¹
  let a := ((κ/2)^r*(-Real.log q))⁻¹
  have hq : 0 < q := sub_pos.mpr hp'
  have hq' : q < 1 := by dsimp [q]; linarith
  have hqlog := neg_pos.mpr (Real.log_neg hq hq')
  have ha : 0 < a := inv_pos.mpr (mul_pos (pow_pos (by positivity) _) hqlog)
  have hA : 1 ≤ A := one_le_pow₀ ((one_le_inv₀ (noiseRadius_pos hp hp')).mpr (noiseRadius_lt_one hp hp').le)
  obtain ⟨K,hK,combine⟩ := simplify_label_estimate r hr A a (1+2/κ) hA ha.le (by positivity)
  refine ⟨K,hK,?_⟩
  intro V _ s D k hs hk P hdeg f W
  let μ := edgeLaw (Fin r → V) p
  let π := μ.real (partiteSuccess k f)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  apply combine D W _ hW (partite_size_le_energy r s p k hs f)
  let z := a*(1+Real.log (2+A^D*W*(1+W)))
  have hz : 0 ≤ z := by
    have hx := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA) D) hW) (show 0 ≤ 1+W by linarith)
    exact mul_nonneg ha.le (by linarith [Real.log_nonneg (show 1 ≤ 2+A^D*W*(1+W) by linarith)])
  have hroot := Real.rpow_nonneg hz β
  change (s:ℝ)*π ≤ 1+2/κ+2*z^β
  by_cases h : z^β ≤ (s:ℝ)
  · let d := ⌊κ*(s:ℝ)/2⌋₊+1
    let t := fun i => (k i+1)/2
    have hd : 0 < d := by dsimp [d]; omega
    have hd' : κ*(s:ℝ)/2 ≤ d := by
      dsimp [d];rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    have hk' (i) : t i + d ≤ k i + 1 := by
      have hx := Nat.floor_le (show 0 ≤ κ*(s:ℝ)/2 by positivity)
      have h' : 2*⌊κ*(s:ℝ)/2⌋₊ ≤ k i := by exact_mod_cast
        (show 2*(⌊κ*(s:ℝ)/2⌋₊:ℝ) ≤ k i by linarith [hk i])
      dsimp [t,d];omega
    obtain ⟨B,hB,hπ⟩ := partite_polynomial_search_bound p hp hp' D k t d hd hk' P hdeg
    change (B.card:ℝ) ≤ A^D*W*(1+W) at hB
    have hzpow : z ≤ (s:ℝ)^(r-1) := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hz _) h (r-1)
      rwa [Real.rpow_inv_natCast_pow hz (by omega : r-1 ≠ 0)] at this
    have hlog := Real.log_le_log (by positivity : 0 < 2+(B.card:ℝ)) (add_le_add_right hB 2)
    have hcut : 1+Real.log (2+B.card) ≤ ((κ/2)^r*(-Real.log q))*(s:ℝ)^(r-1) := by
      have hpos : 0 < (κ/2)^r*(-Real.log q) := by positivity
      have hz' : (1+Real.log (2+A^D*W*(1+W)))/((κ/2)^r*(-Real.log q)) ≤ (s:ℝ)^(r-1) := by
        simpa [div_eq_mul_inv,mul_comm,a,z] using hzpow
      linarith [(div_le_iff₀ hpos).mp hz']
    have hmin (i) : κ*(s:ℝ)/2 ≤ t i := by
      have hh : k i ≤ 2*t i := by dsimp [t];omega
      linarith [hk i,(show (k i:ℝ) ≤ 2*(t i:ℝ) by exact_mod_cast hh)]
    have htail := balanced_first_moment_exp B k t κ q hκ hq hq' hs
      (fun i => by dsimp [t];omega) hmin (by omega) hcut
    have hup : π ≤ Real.exp (-(s:ℝ)) + (1:ℝ)/d := hπ.trans (add_le_add htail le_rfl)
    have h1 : (s:ℝ)*Real.exp (-(s:ℝ)) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (s:ℝ)]
    have h2 : (s:ℝ)*((1:ℝ)/d) ≤ 2/κ := by
      rw [← mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ (by exact_mod_cast hd) hκ).mpr
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg s : (0:ℝ) ≤ _),h1,h2,hroot]
  · have hπ : π ≤ 1 := measureReal_le_one
    have := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg s : (0:ℝ) ≤ _)
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hκ.le]
end CliqueSearch.Hypergraph
