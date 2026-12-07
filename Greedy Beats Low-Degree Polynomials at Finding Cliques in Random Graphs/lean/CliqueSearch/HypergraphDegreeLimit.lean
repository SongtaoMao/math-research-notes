import CliqueSearch.HypergraphPartiteSeed
import CliqueSearch.HypergraphOverlap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Vanishing success under the degree scaling in the hypergraph lower bound. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Filter MeasureTheory BiasedCube
open scoped Topology

/-- This normalization applies to the success probabilities of either
hypergraph model. It also allows degrees and targets to vary with n. -/
theorem success_tends_to_zero (r : ℕ) (hr : 2 ≤ r) (Γ K : ℝ) (hΓ : 0 ≤ Γ)
    (hK : 0 ≤ K) (s D : ℕ → ℕ) (π : ℕ → ℝ) (hπ : ∀ n,0 ≤ π n)
    (hs : Tendsto s atTop atTop)
    (hd : Tendsto (fun n => (D n:ℝ)/(s n:ℝ)^(r-1)) atTop (𝓝 0))
    (hb : ∀ᶠ n : ℕ in atTop, (s n:ℝ)*π n ≤ K*(1+
      (Real.log (2+Γ*s n))^(((r-1:ℕ):ℝ)⁻¹)+((D n:ℝ)*(Γ*s n))^((r:ℝ)⁻¹))) :
    Tendsto π atTop (𝓝 0) := by
  let β := ((r-1:ℕ):ℝ)⁻¹
  let α := (r:ℝ)⁻¹
  have hβ : 0 ≤ β := by dsimp [β];positivity
  have hβ' : β ≤ 1 := (inv_le_one₀ (by exact_mod_cast (show 0 < r-1 by omega))).mpr
    (by exact_mod_cast (show 1 ≤ r-1 by omega))
  have hα : 0 < α := inv_pos.mpr (by exact_mod_cast (show 0 < r by omega))
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hs
  have hi : Tendsto (fun n => (s n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have hlog : Tendsto (fun n => Real.log (s n:ℝ)/(s n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
  have hD : Tendsto (fun n => (Γ*((D n:ℝ)/(s n:ℝ)^(r-1)))^α) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
      (show Tendsto (fun n => Γ*((D n:ℝ)/(s n:ℝ)^(r-1))) atTop (𝓝 0) by simpa using hd.const_mul Γ)
    simpa [Function.comp_def,Real.zero_rpow hα.ne'] using h
  let c := 2+Real.log (2+Γ)
  apply squeeze_zero' (Eventually.of_forall hπ) (g := fun n => K*(c*(s n:ℝ)⁻¹+
    Real.log (s n:ℝ)/(s n:ℝ)+(Γ*((D n:ℝ)/(s n:ℝ)^(r-1)))^α))
  · filter_upwards [hs.eventually_ge_atTop 1,hb] with n hs1 hb'
    let x : ℝ := s n
    have hx1 : 1 ≤ x := by dsimp [x];exact_mod_cast hs1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hxΓ : 0 ≤ Γ*x := mul_nonneg hΓ hx0.le
    have hz : 0 ≤ Real.log (2+Γ*x) := Real.log_nonneg (by linarith)
    have hlog' : Real.log (2+Γ*x) ≤ Real.log (2+Γ)+Real.log x := by
      rw [←Real.log_mul (by positivity : (2+Γ) ≠ 0) hx0.ne']
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hroot : Real.log (2+Γ*x)^β ≤ 1+Real.log (2+Γ*x) := by
      rcases le_total (Real.log (2+Γ*x)) 1 with h | h
      · linarith [Real.rpow_le_one hz h hβ]
      · linarith [Real.rpow_le_self_of_one_le h hβ']
    have eq : ((D n:ℝ)*(Γ*x))^α / x = (Γ*((D n:ℝ)/x^(r-1)))^α := by
      calc
        _ = (((D n:ℝ)*(Γ*x))/x^r)^α := by
          rw [Real.div_rpow (by positivity) (pow_nonneg hx0.le _),Real.pow_rpow_inv_natCast hx0.le (by omega : r ≠ 0)]
        _ = _ := by
          congr 1
          rw [show x^r = x^(r-1)*x by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
          field_simp
    have hupper := (le_div_iff₀ hx0).mpr (show π n*x ≤ _ by simpa [x,mul_comm (π n)] using hb')
    change π n ≤ K*(c*x⁻¹+Real.log x/x+(Γ*((D n:ℝ)/x^(r-1)))^α)
    apply hupper.trans
    change K*(1+Real.log (2+Γ*x)^β+((D n:ℝ)*(Γ*x))^α)/x ≤ _
    rw [mul_div_assoc, add_div,eq]
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hK
    rw [← div_eq_mul_inv,← add_div]
    exact div_le_div_of_nonneg_right (by dsimp [c];linarith) hx0.le
  · simpa using (((hi.const_mul c).add hlog).add hD).const_mul K

/-- Convert the logarithmic little-o assumption to the target size scale.
Only the lower comparison between the target and the logarithmic scale is
needed. -/
theorem normalized_degree_of_sublog (r : ℕ) (s D : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hscale : ∀ᶠ n : ℕ in atTop,c*Real.log n ≤ (s n:ℝ)^(r-1))
    (hd : Tendsto (fun n => (D n:ℝ)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n => (D n:ℝ)/(s n:ℝ)^(r-1)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    (g := fun n => ((D n:ℝ)/Real.log n)/c)
  · filter_upwards [hscale,eventually_ge_atTop 2] with n hs hn
    have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [div_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hl hc)
    linarith
  · simpa using hd.div_const c

/-- The asymptotic lower bound for the ordinary uniform model with
arbitrary independent seeds. -/
theorem ordinary_sublogarithmic_degree (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (Γ c : ℝ) (hΓ : 0 ≤ Γ) (hc : 0 < c)
    (s D : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hscale : ∀ᶠ n : ℕ in atTop,c*Real.log n ≤ (s n:ℝ)^(r-1))
    (hd : Tendsto (fun n => (D n:ℝ)/Real.log n) atTop (𝓝 0))
    (Ω : ℕ → Type) [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (P : ∀ n,Ω n → Fin n → MvPolynomial (UniformEdge (Fin n) r) ℝ)
    (hdeg : ∀ᶠ n : ℕ in atTop,∀ w i,(P n w i).totalDegree ≤ D n) :
    let μ := fun n => edgeLaw (UniformEdge (Fin n) r) p
    let f := fun n (w : Ω n) i (g : UniformGraph r n) => MvPolynomial.eval (fun e => bit (g e)) (P n w i)
    (∀ᶠ n : ℕ in atTop, ∀ i, Measurable fun x : UniformGraph r n × Ω n => f n x.2 i x.1) →
    (∀ᶠ n : ℕ in atTop, (∫⁻ x, ENNReal.ofReal (∑ i,f n x.2 i x.1^2) ∂(μ n).prod (ν n)) ≤
      ENNReal.ofReal (Γ*s n)) →
    Tendsto (fun n => ((μ n).prod (ν n)).real {x | x.1 ∈ uniformSuccess r (s n) (f n x.2)})
      atTop (𝓝 0) := by
  intro μ f hm hb
  obtain ⟨K,hK,h⟩ := uniform_randomized_degree_bound r hr p hp hp'
  apply success_tends_to_zero r hr Γ K hΓ hK.le s D _ (fun _ => measureReal_nonneg) hs
    (normalized_degree_of_sublog r s D c hc hscale hd)
  filter_upwards [hdeg,hm,hb] with n hD hM hB
  exact h (ν n) (s n) (D n) Γ hΓ (P n) hD hM hB

/-- The same implication with varying part quotas of comparable sizes. -/
theorem balanced_sublogarithmic_degree (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (Γ c κ : ℝ) (hΓ : 0 ≤ Γ) (hc : 0 < c) (hκ : 0 < κ)
    (s D : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hscale : ∀ᶠ n : ℕ in atTop,c*Real.log n ≤ (s n:ℝ)^(r-1))
    (hd : Tendsto (fun n => (D n:ℝ)/Real.log n) atTop (𝓝 0))
    (k : ℕ → Fin r → ℕ) (hk : ∀ᶠ n : ℕ in atTop,(∑ i,k n i) = s n ∧ ∀ i,κ*(s n:ℝ) ≤ k n i)
    (Ω : ℕ → Type) [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (P : ∀ n,Ω n → Fin r × Fin n → MvPolynomial (Fin r → Fin n) ℝ)
    (hdeg : ∀ᶠ n : ℕ in atTop,∀ w i,(P n w i).totalDegree ≤ D n) :
    let μ := fun n => edgeLaw (Fin r → Fin n) p
    let f := fun n (w : Ω n) i (g : (Fin r → Fin n) → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P n w i)
    (∀ᶠ n : ℕ in atTop,∀ i,Measurable fun x : ((Fin r → Fin n) → Bool) × Ω n => f n x.2 i x.1) →
    (∀ᶠ n : ℕ in atTop,(∫⁻ x, ENNReal.ofReal (∑ i,f n x.2 i x.1^2) ∂(μ n).prod (ν n)) ≤
      ENNReal.ofReal (Γ*s n)) →
    Tendsto (fun n => ((μ n).prod (ν n)).real {x | x.1 ∈ partiteSuccess (k n) (f n x.2)})
      atTop (𝓝 0) := by
  intro μ f hm hb
  obtain ⟨K,hK,h⟩ := partite_randomized_degree_bound r hr p hp hp' κ hκ
  apply success_tends_to_zero r hr Γ K hΓ hK.le s D _ (fun _ => measureReal_nonneg) hs
    (normalized_degree_of_sublog r s D c hc hscale hd)
  filter_upwards [hdeg,hm,hb,hk] with n hD hM hB hks
  exact h (ν n) (s n) (D n) Γ hΓ (k n) hks.1 hks.2 (P n) hD hM hB

end CliqueSearch.Hypergraph
