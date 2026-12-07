import CliqueSearch.HypergraphSeed
import CliqueSearch.HypergraphPartiteBound

/-! Quantitative degree lower bound for arbitrary independent seeds in
the partite hypergraph model. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube
open scoped BigOperators

theorem partite_randomized_degree_bound (r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V Ω : Type} [Fintype V] [MeasurableSpace Ω]
      (ν : Measure Ω) [IsProbabilityMeasure ν] (s D : ℕ) (Γ : ℝ) (_hΓ : 0 ≤ Γ)
      (k : Fin r → ℕ) (_hs : ∑ i,k i = s) (_hk : ∀ i,κ*(s:ℝ) ≤ k i)
      (P : Ω → Fin r × V → MvPolynomial (Fin r → V) ℝ) (_hd : ∀ w i,(P w i).totalDegree ≤ D),
      let μ := edgeLaw (Fin r → V) p
      let f := fun w i (g : (Fin r → V) → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P w i)
      (∀ i, Measurable fun x : ((Fin r → V) → Bool) × Ω => f x.2 i x.1) →
      (∫⁻ x, ENNReal.ofReal (∑ i,f x.2 i x.1 ^ 2) ∂μ.prod ν) ≤ ENNReal.ofReal (Γ*s) →
      (s:ℝ)*(μ.prod ν).real {x | x.1 ∈ partiteSuccess k (f x.2)} ≤
        K*(1+(Real.log (2+Γ*s))^(((r-1:ℕ):ℝ)⁻¹)+((D:ℝ)*(Γ*s))^((r:ℝ)⁻¹)) := by
  classical
  obtain ⟨K,hK,hfix⟩ := partite_fixed_degree_bound r hr p hp hp' κ hκ
  refine ⟨K,hK,?_⟩
  intro V Ω _ _ ν _ s D Γ hΓ k hs hk P hd μ f hm hbudget
  let A : Set (((Fin r → V) → Bool) × Ω) := {x | x.1 ∈ partiteSuccess k (f x.2)}
  have hA : MeasurableSet A := by
    have eq : A = ⋃ S : Fin r → Finset V, ({x | ∀ i,(S i).card = k i} ∩
        (Prod.fst ⁻¹' absentOn (Fintype.piFinset S)) ∩
        ⋂ (i : Fin r) (v : V), {x | v ∈ S i → 1 ≤ f x.2 (i,v) x.1}) := by
      ext x
      simp [A,partiteSuccess,and_assoc]
    rw [eq]
    refine MeasurableSet.iUnion fun S => ((MeasurableSet.const _).inter
      ((Set.toFinite _).measurableSet.preimage measurable_fst)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun v => ?_)
    by_cases hv : v ∈ S i
    · simpa [hv] using measurableSet_le measurable_const (hm (i,v))
    · simp [hv]
  let F := fun x : ((Fin r → V) → Bool) × Ω => ∑ i,f x.2 i x.1 ^ 2
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun i _ => (hm i).pow_const _
  apply average_joint_search μ ν A hA F hFm (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    s D (Γ*s) K _ _ (Nat.cast_nonneg _) (mul_nonneg hΓ (Nat.cast_nonneg _)) hK.le
    (by positivity) ((inv_le_one₀ (by exact_mod_cast (show 0 < r-1 by omega))).mpr
      (by exact_mod_cast (show 1 ≤ r-1 by omega))) (by positivity)
    ((inv_le_one₀ (by exact_mod_cast (show 0 < r by omega))).mpr (by exact_mod_cast (show 1 ≤ r by omega)))
    hbudget
  intro w
  dsimp only [F]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact hfix s D k hs hk (P w) (hd w)
end CliqueSearch.Hypergraph
