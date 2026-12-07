import CliqueSearch.HypergraphThresholdConstruction
import CliqueSearch.HypergraphThresholdDegree

/-! Constant seeds embed the deterministic construction into the randomized
degree minimization problem. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory MvPolynomial BiasedCube

theorem partiteAchievable_of_deterministic {r n D : ℕ} (p : unitInterval) (k : Fin r → ℕ) (Γ δ : ℝ)
    (P : Fin r × Fin n → MvPolynomial (Fin r → Fin n) ℝ) (hd : ∀ i,(P i).totalDegree ≤ D)
    (he : (∫ g, ∑ i,(eval (fun e => bit (g e)) (P i))^2 ∂edgeLaw (Fin r → Fin n) p) ≤ Γ*(∑ i,k i))
    (hπ : δ ≤ (edgeLaw (Fin r → Fin n) p).real (partiteSuccess k
      (fun i g => eval (fun e => bit (g e)) (P i)))) : partiteAchievable (n:=n) p k Γ δ D := by
  classical
  let μ := edgeLaw (Fin r → Fin n) p
  let ν := Measure.dirac (():Unit)
  let E := partiteSuccess k (fun i g => eval (fun e => bit (g e)) (P i))
  let F := fun g : (Fin r → Fin n) → Bool => ∑ i,(eval (fun e => bit (g e)) (P i))^2
  have mp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  refine ⟨Unit,inferInstance,ν,inferInstance,fun _ => P,fun _ => hd,fun _ => .of_discrete,?_,?_⟩
  · change (∫⁻ x, ENNReal.ofReal (F x.1) ∂μ.prod ν) ≤ _
    have h := lintegral_map (μ:=μ.prod ν) (measurable_of_finite (fun g => ENNReal.ofReal (F g))) mp.measurable
    rw [mp.map_eq] at h
    rw [← h,← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all μ fun g => Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal he
  · change δ ≤ (μ.prod ν).real (Prod.fst ⁻¹' E)
    rw [measureReal_def,← Measure.map_apply mp.measurable (Set.toFinite _).measurableSet,mp.map_eq]
    exact hπ

theorem partite_achievable_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r k : ℕ) (p : unitInterval) (a : Fin r → ℕ) (_ha : ∀ i,a i ≤ n)
      (Γ δ : ℝ) (_hΓ : C ≤ Γ)
      (_hδ : δ ≤ 1-k*Real.exp (-((n/k:ℕ):ℝ)*(1-(p:ℝ))^(∏ i,a i))),
      partiteAchievable (n:=n) p (Fin.cons k a) Γ δ (6*∏ i,a i) := by
  obtain ⟨C,hC,h⟩ := balanced_canonical_construction
  refine ⟨C,hC,?_⟩
  intro n r k p a ha Γ δ hΓ hδ
  obtain ⟨P,hP,hen,hπ⟩ := h n r k p a ha
  apply partiteAchievable_of_deterministic p (Fin.cons k a) Γ δ P hP _ (hδ.trans hπ)
  rw [Fin.sum_univ_succ,Nat.cast_add,Nat.cast_sum]
  exact hen.trans (mul_le_mul_of_nonneg_right hΓ (by positivity))

end CliqueSearch.Hypergraph
