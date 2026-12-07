import CliqueSearch.DeterministicChoice
import CliqueSearch.Centered

/-! Finite block construction, before choosing the parameters as functions of n. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem countLaw_integral (m s : ℕ) (p ρ : unitInterval) (v : ℕ → ℝ) :
    (∫ z, v z ∂countLaw m s p ρ) = ∫ ω, v (localCount m s ω) ∂retentionLaw p ρ (Finset.univ.powersetCard s) :=
  integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete

theorem countLaw_integrable (m s : ℕ) (p ρ : unitInterval) (v : ℕ → ℝ) :
    Integrable v (countLaw m s p ρ) := by
  have : IsProbabilityMeasure (retentionLaw p ρ (Finset.univ.powersetCard s : Finset (Finset (Fin m)))) := by
    unfold retentionLaw jointLaw; infer_instance
  exact (integrable_map_measure AEStronglyMeasurable.of_discrete Measurable.of_discrete.aemeasurable).mpr
    Integrable.of_finite

/-- Admissibility of the retention probability follows already from the
    numerical overlap bound. The binomial lower bound is the case t=s of
    the sampling-without-replacement estimate. -/
theorem retention_admissible {m s : ℕ} (p : unitInterval) {r q : ℝ}
    (hs : 0 < s) (hr : r ≤ 1) (hq : 1 ≤ q)
    (budget : 1 ≤ (p:ℝ)^(s.choose 2)*q^s)
    (small : 10*(s:ℝ)*s*q ≤ (m:ℝ)/2) : r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose 2) := by
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have q0 : 0 ≤ q := by linarith
  have sq : (s:ℝ)*q ≤ m := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 10*s by linarith)
      (mul_nonneg (Nat.cast_nonneg s) q0)
    nlinarith only [h,small,Nat.cast_nonneg (α:=ℝ) m]
  have sm : s ≤ m := by
    have h := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) s)
    exact_mod_cast (show (s:ℝ) ≤ m by linarith)
  have ratio := choose_ratio_pow s m s sm le_rfl
  simp only [Nat.choose_self,one_mul] at ratio
  have ratio' : (m:ℝ)^s ≤ (m.choose s:ℝ)*(s:ℝ)^s := by exact_mod_cast ratio
  have hqs : q^s ≤ (m.choose s:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos (show (0:ℝ)<s by linarith) s)
    rw [← mul_pow, mul_comm q]
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg s) q0) sq _).trans ratio'
  exact hr.trans (budget.trans ((mul_le_mul_of_nonneg_left hqs (pow_nonneg p.2.1 _)).trans_eq (mul_comm _ _)))

/-- The energy constant is uniform in the density, the number of blocks,
    and their size. The finite assumptions are exactly the numerical choices
    made before the moment calculation in Section 3. -/
def exactCliqueScores {n : ℕ} (G : Graph n) (y : Fin n → ℝ) (s : ℕ) : Prop :=
  ∃ S : Finset (Fin n), G.IsClique (S : Set _) ∧ S.card = s ∧
    (∀ i ∈ S, y i = 1) ∧ (∀ i ∉ S, y i ≤ 0)

theorem exactCliqueScores_success {n s : ℕ} {G : Graph n} {y : Fin n → ℝ}
    (h : exactCliqueScores G y s) : success G y s 0 := by
  obtain ⟨S,hS,hs,hin,hout⟩ := h
  exact success_of_clique_scores hS hs.ge hin hout

theorem finite_upper_bound_exact :
    ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (n B m s : ℕ) (p : unitInterval) (r q : ℝ),
      0 < B → B*m ≤ n → 0 < s → s ≤ m → 0 < r → r ≤ 1/2 → 1 ≤ (B:ℝ)*r^2 →
      0 ≤ q → 1 ≤ (p:ℝ)^(s.choose 2)*q^s → 10*(s:ℝ)*s*q ≤ (m:ℝ)/2 →
      r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose 2) →
      ∃ f : Score n, HasDegree (6*s.choose 2) f ∧
        meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ₀*s) ∧
        (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬exactCliqueScores G (f G) s} ≤ 8*r := by
  classical
  obtain ⟨K,hK,gate⟩ := gate_budget_from_factorial_moments
  refine ⟨2*K, by positivity, ?_⟩
  intro n B m s p r q hB hn hs hsm hr hr' hBr hq hbud hsmall hnum
  let t := (m.choose s:ℝ)*(p:ℝ)^(s.choose 2)
  have ht : 0 < t := hr.trans_le hnum
  let ρ : unitInterval := ⟨r/t, div_nonneg hr.le ht.le, (div_le_one ht).mpr hnum⟩
  have hrate : (m.choose s:ℝ)*(p:ℝ)^(s.choose 2)*ρ = r := by
    change t*(r/t) = r
    field_simp
  obtain ⟨J⟩ : Nonempty (Fin B × Fin m ↪ Fin n) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hn)
  have bm : Nonempty (Fin B × Fin m) := ⟨⟨⟨0,hB⟩,⟨0,hs.trans_le hsm⟩⟩⟩
  let owner (v : Fin n) := (Function.invFun J v).1
  let seed := blockSeedLaw B m s ρ
  let P := jointLaw n p seed
  let Z := fun b ω => blockCounts J s ω b
  let f := fun R => blockScore (blockCandidates J s R) owner r
  let μ := countLaw m s p ρ
  have : IsProbabilityMeasure P := by dsimp [P,jointLaw,seed]; infer_instance
  have hdeg (R) : HasDegree (6*s.choose 2) (f R) :=
    blockScore_hasDegree _ _ _ (blockCandidates_card J s R)
  have hfam (R b T) (hT : T ∈ blockCandidates J s R b) (i) (hi : i ∈ T) : owner i = b := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hi
    exact congrArg Prod.fst (Function.leftInverse_invFun J.injective (b,v))
  have mean : (∫ z : ℕ, (z:ℝ) ∂μ) = r := by
    rw [countLaw_integral]
    simpa [localCount, hrate] using retained_cliques_first_moment (s:=s) p ρ (Finset.univ : Finset (Fin m))
  have fac (k : ℕ) (hk : k+1 ≤ 10) :
      (∫ z : ℕ, (z.descFactorial (k+1):ℝ) ∂μ) ≤ r*(2*r)^k := by
    rw [countLaw_integral]
    simpa [localCount,hrate] using block_factorial_moments p ρ (Finset.univ : Finset (Fin m))
      hs (by simpa using hsm) q hq hbud (by simpa using hsmall) k hk
  have transInt (b : Fin B) (v : ℕ → ℝ) : (∫ ω, v (Z b ω) ∂P) = ∫ z, v z ∂μ := by
    change _ = ∫ z, v z ∂countLaw m s p ρ
    rw [← (blockCount_law J p ρ s b).map_eq, integral_map Measurable.of_discrete.aemeasurable
      AEStronglyMeasurable.of_discrete]
  have hnorm := gate P Z (blockCounts_independent J p ρ s) r hr.le (by linarith)
    (fun b => (transInt b (fun z => (z:ℝ))).trans mean)
    (fun b => (transInt b (fun z => (z.descFactorial 2:ℝ))).le.trans (by
      exact (fac 1 (by decide)).trans_eq (by ring)))
    (fun b => (transInt b (fun z => (z.descFactorial 10:ℝ))).le.trans (fac 9 (by decide)))
  have hcost : (∫ ω, energy (f ω.2 ω.1) ∂P) ≤ K*s := by
    let cost := fun ω => ∑ b : Fin B, (Z b ω : ℝ)^2 *
      (blockWeight (1+b.val*r) (∑ j ∈ Finset.univ.filter (· < b), (Z j ω:ℝ)))^2
    have per (ω) : energy (f ω.2 ω.1) ≤ (s:ℝ)*cost ω := by
      have hz (b : Fin B) := count_eq_blockCounts J s ω b
      simpa [f,cost,Z,prefixPoly,eval_countPoly,hz] using
        blockScore_energy_le (blockCandidates J s ω.2) owner r ω.1 (blockCandidates_card J s ω.2)
    calc
      _ ≤ ∫ ω, (s:ℝ)*cost ω ∂P := integral_mono Integrable.of_finite Integrable.of_finite per
      _ ≤ _ := by rw [integral_const_mul, mul_comm K]; exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  have succ (ω) (b : Fin B) (h : blockCounts J s ω ∈ firstUnique b) : exactCliqueScores ω.1 (f ω.2 ω.1) s := by
    have h1 := (count_eq_blockCounts J s ω b).trans h.1
    obtain ⟨S,hS⟩ := Finset.card_eq_one.mp h1
    have hcount : S ∈ counted ω.1 (blockCandidates J s ω.2 b) := by simp [hS]
    have hc := blockCandidates_card J s ω.2 b S (Finset.mem_filter.mp hcount).1
    refine ⟨S,(Finset.mem_filter.mp hcount).2,hc,?_⟩
    exact blockScore_selects _ owner r ω.1 b S (hfam ω.2) (fun j hj =>
      Finset.card_eq_zero.mp ((count_eq_blockCounts J s ω j).trans (h.2 j hj))) hS
  have sqfac (z : ℕ) : (z:ℝ)*((z:ℝ)-1) = (z.descFactorial 2:ℝ) := by
    cases z with
    | zero => norm_num [Nat.descFactorial]
    | succ z => simp [Nat.descFactorial]; ring
  have herror := first_block_failure_of_moments (B:=B) μ hr hr' hBr
    (countLaw_integrable _ _ _ _ _) (countLaw_integrable _ _ _ _ _) mean (by
      simp_rw [sqfac]; exact (fac 1 (by decide)).trans_eq (by ring))
  have fail : P.real {ω | ¬exactCliqueScores ω.1 (f ω.2 ω.1) s} ≤ 4*r := by
    let bad : Set (Fin B → ℕ) := (⋃ b : Fin B, firstUnique b)ᶜ
    have sub : {ω | ¬exactCliqueScores ω.1 (f ω.2 ω.1) s} ⊆ blockCounts J s ⁻¹' bad := by
      intro ω hω hb
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hb
      exact hω (succ ω b hb)
    apply (measureReal_mono (μ:=P) sub).trans
    change (P (blockCounts J s ⁻¹' bad)).toReal ≤ _
    rw [← Measure.map_apply (blockCounts_law J p ρ s).measurable (.of_discrete : MeasurableSet bad),
      (blockCounts_law J p ρ s).map_eq]
    exact herror
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨R,hfail,henergy⟩ := fix_bad_event_and_energy p seed f
    (fun R => {G | ¬exactCliqueScores G (f R G) s}) (4*r) (K*s) (by positivity)
    (mul_pos hK hsR) fail hcost
  exact ⟨f R,hdeg R, by simpa [mul_assoc] using henergy, by linarith⟩

theorem finite_upper_bound :
    ∃ Γ₀ : ℝ, 0 < Γ₀ ∧ ∀ (n B m s : ℕ) (p : unitInterval) (r q : ℝ),
      0 < B → B*m ≤ n → 0 < s → s ≤ m → 0 < r → r ≤ 1/2 → 1 ≤ (B:ℝ)*r^2 →
      0 ≤ q → 1 ≤ (p:ℝ)^(s.choose 2)*q^s → 10*(s:ℝ)*s*q ≤ (m:ℝ)/2 →
      r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose 2) →
      ∃ f : Score n, HasDegree (6*s.choose 2) f ∧
        meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ₀*s) ∧
        1-successProb p (Measure.dirac ()) (deterministic f) s 0 ≤ 8*r := by
  obtain ⟨Γ,hΓ,H⟩ := finite_upper_bound_exact
  refine ⟨Γ,hΓ,?_⟩
  intro n B m s p r q hB hn hs hsm hr hr' hBr hq hbud hsmall hnum
  obtain ⟨f,hf,he,h⟩ := H n B m s p r q hB hn hs hsm hr hr' hBr hq hbud hsmall hnum
  refine ⟨f,hf,he,?_⟩
  rw [deterministic_probability]
  exact (measureReal_mono (μ:=SimpleGraph.binomialRandom (Fin n) p)
    (show {G | ¬success G (f G) s 0} ⊆ {G | ¬exactCliqueScores G (f G) s} from
      fun _ h₁ h₂ => h₁ (exactCliqueScores_success h₂))).trans h

end CliqueSearch
