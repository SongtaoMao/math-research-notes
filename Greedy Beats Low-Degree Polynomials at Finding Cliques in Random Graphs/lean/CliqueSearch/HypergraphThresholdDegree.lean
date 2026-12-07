import CliqueSearch.HypergraphPartiteSeed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! With fixed norm factor and fixed positive success probability, the
quantitative hypergraph estimate forces degree at least a constant times
the target size to the number of earlier parts. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Filter MeasureTheory MvPolynomial BiasedCube
open scoped Topology

theorem degree_lower_at_constant_probability (r : ℕ) (hr : 1 ≤ r) (Γ K δ : ℝ)
    (hΓ : 0 < Γ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ D : ℕ,
      (s:ℝ)*δ ≤ K*(1+(Real.log (2+Γ*s))^((r:ℝ)⁻¹)+((D:ℝ)*(Γ*s))^(((r+1:ℕ):ℝ)⁻¹)) →
      c*(s:ℝ)^r ≤ D := by
  let c := (δ/(2*K))^(r+1)/Γ
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  let M := Real.log (2+Γ)
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.isLittleO_log_id_atTop.comp_tendsto ht
  have ht' : Tendsto (fun s : ℕ => 2+Γ*(s:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num : 0 ≤ (2:ℝ))) (ht.const_mul_atTop hΓ)
  have hlog := Real.tendsto_log_atTop.comp ht'
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  filter_upwards [eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (4*K*(1+M)/δ),hl.bound (show 0 < δ/(4*K) by positivity)] with s hs hl₁ hs₁ hl₂
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by linarith
  change 1 ≤ Real.log (2+Γ*s) at hl₁
  change 4*K*(1+M)/δ ≤ (s:ℝ) at hs₁
  have ha := (div_le_iff₀ hδ).mp hs₁
  change ‖Real.log s‖ ≤ δ/(4*K)*‖(s:ℝ)‖ at hl₂
  rw [Real.norm_of_nonneg (Real.log_nonneg hs'),Real.norm_of_nonneg hs0.le] at hl₂
  have hb := (le_div_iff₀ (show 0 < 4*K by positivity)).mp (show Real.log s ≤ δ*s/(4*K) by
    simpa only [div_mul_eq_mul_div] using hl₂)
  have hg : Real.log (2+Γ*s) ≤ M+Real.log s := by
    rw [← Real.log_mul (by positivity : (2+Γ) ≠ 0) hs0.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have root := Real.rpow_le_self_of_one_le hl₁ ((inv_le_one₀ (by linarith : 0 < (r:ℝ))).mpr hr')
  have discard : K*(1+(Real.log (2+Γ*s))^((r:ℝ)⁻¹)) ≤ (s:ℝ)*δ/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (root.trans hg) hK.le,ha,hb]
  intro D h
  have rv : δ/(2*K)*(s:ℝ) ≤ ((D:ℝ)*(Γ*s))^(((r+1:ℕ):ℝ)⁻¹) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*K)]
    nlinarith only [h,discard]
  have HH := pow_le_pow_left₀ (show 0 ≤ δ/(2*K)*(s:ℝ) by positivity) rv (r+1)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (D:ℝ)*(Γ*s)),
    inv_mul_cancel₀ (by positivity : ((r+1:ℕ):ℝ) ≠ 0), Real.rpow_one,pow_succ (s:ℝ)] at HH
  have bound : (δ/(2*K))^(r+1)*(s:ℝ)^r ≤ D*Γ := by
    apply le_of_mul_le_mul_right (a:= (s:ℝ)) _ hs0
    linarith only [HH]
  dsimp [c]
  rw [div_mul_eq_mul_div,div_le_iff₀ hΓ]
  exact bound

/-- The common notion of achievable degree allows any independent probability
space for the seed, and uses the exact quotas in each part. -/
def partiteAchievable {r n : ℕ} (p : unitInterval) (k : Fin r → ℕ) (Γ δ : ℝ) (D : ℕ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (ν : Measure Ω), IsProbabilityMeasure ν ∧
    ∃ P : Ω → Fin r × Fin n → MvPolynomial (Fin r → Fin n) ℝ,
      (∀ w i,(P w i).totalDegree ≤ D) ∧
      let μ := edgeLaw (Fin r → Fin n) p
      let f := fun w i (g : (Fin r → Fin n) → Bool) => eval (fun e => bit (g e)) (P w i)
      (∀ i, Measurable fun x : ((Fin r → Fin n) → Bool) × Ω => f x.2 i x.1) ∧
      (∫⁻ x, ENNReal.ofReal (∑ i, f x.2 i x.1 ^2) ∂μ.prod ν) ≤ ENNReal.ofReal (Γ*(∑ i,k i)) ∧
      δ ≤ (μ.prod ν).real {x | x.1 ∈ partiteSuccess k (f x.2)}

theorem partite_achievable_lower (r : ℕ) (hr : 1 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (κ Γ δ : ℝ)
    (hκ : 0 < κ) (hΓ : 0 < Γ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ {n D : ℕ} (k : Fin (r+1) → ℕ),
      (∑ i,k i)=s → (∀ i, κ*(s:ℝ) ≤ k i) →
      partiteAchievable (n:=n) p k Γ δ D → c*(s:ℝ)^r ≤ D := by
  obtain ⟨K,hK,bound⟩ := partite_randomized_degree_bound (r+1) (by omega) p hp hp' κ hκ
  obtain ⟨c,hc,deg⟩ := degree_lower_at_constant_probability r hr Γ K δ hΓ hK hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [deg] with s hs
  intro n D k hsum hk real
  rcases real with ⟨Ω,m,ν,hν,P,hd,hm,hen,hprob⟩
  rw [hsum] at hen
  have hh := bound ν s D Γ hΓ.le k hsum hk P hd hm hen
  exact hs D ((mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg s)).trans (by simpa using hh))

end CliqueSearch.Hypergraph
