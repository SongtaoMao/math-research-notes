import CliqueSearch.FiniteUpper
import CliqueSearch.BudgetChoice
import CliqueSearch.BudgetGate
import CliqueSearch.BudgetEmpty

noncomputable section
namespace CliqueSearch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem finite_budget_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (n B m s d L : ℕ) (p : unitInterval) (r q T Γ : ℝ),
      0 < B → B*m ≤ n → 0 < s → s ≤ m → 0 < r → r ≤ 1/2 → 1 ≤ (B:ℝ)*r^2 →
      0 ≤ q → 1 ≤ (p:ℝ)^(s.choose 2)*q^s → (L:ℝ)*(s:ℝ)*s*q ≤ (m:ℝ)/2 →
      r ≤ (m.choose s:ℝ)*(p:ℝ)^(s.choose 2) → 10 ≤ L → 2*d ≤ L → Odd d → 0 ≤ T → 1 < Γ →
      (1+2*r)*(1+2*r+(T+r)*budgetExpTail T d+8*K/(1+T)) ≤ (1+Γ)/2 →
      ∃ f : Score n, HasDegree ((max d 5+1)*s.choose 2) f ∧
        meanEnergy p (Measure.dirac ()) (deterministic f) ≤ ENNReal.ofReal (Γ*s) ∧
        1-successProb p (Measure.dirac ()) (deterministic f) s 0 ≤ (8*Γ/(Γ-1))*r := by
  classical
  obtain ⟨K,hK,gate⟩ := budget_gate
  refine ⟨K,hK,?_⟩
  intro n B m s d L p r q T Γ hB hn hs hsm hr hr' hBr hq hbud hsmall hnum hL hdL hd hT hΓ hnumb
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
  let f := fun R => budgetScore d T r (blockCandidates J s R) owner
  let μ := countLaw m s p ρ
  have : IsProbabilityMeasure P := by dsimp [P,jointLaw,seed]; infer_instance
  have hdeg (R) : HasDegree ((max d 5+1)*s.choose 2) (f R) :=
    budgetScore_degree d T r _ _ (blockCandidates_card J s R)
  have hfam (R b T) (hT : T ∈ blockCandidates J s R b) (i) (hi : i ∈ T) : owner i = b := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hi
    exact congrArg Prod.fst (Function.leftInverse_invFun J.injective (b,v))
  have mean : (∫ z : ℕ, (z:ℝ) ∂μ) = r := by
    rw [countLaw_integral]
    simpa [localCount, hrate] using retained_cliques_first_moment (s:=s) p ρ (Finset.univ : Finset (Fin m))
  have fac (k : ℕ) (hk : k+1 ≤ L) :
      (∫ z : ℕ, (z.descFactorial (k+1):ℝ) ∂μ) ≤ r*(2*r)^k := by
    rw [countLaw_integral]
    simpa [localCount,hrate] using block_factorial_moments_upto (L:=L) p ρ (Finset.univ : Finset (Fin m))
      hs (by simpa using hsm) q hq hbud (by simpa using hsmall) k hk
  have transInt (b : Fin B) (v : ℕ → ℝ) : (∫ ω, v (Z b ω) ∂P) = ∫ z, v z ∂μ := by
    change _ = ∫ z, v z ∂countLaw m s p ρ
    rw [← (blockCount_law J p ρ s b).map_eq, integral_map Measurable.of_discrete.aemeasurable
      AEStronglyMeasurable.of_discrete]
  have sqfac (z : ℕ) : (z:ℝ)*((z:ℝ)-1) = (z.descFactorial 2:ℝ) := by
    cases z with
    | zero => norm_num [Nat.descFactorial]
    | succ z => simp [Nat.descFactorial]; ring
  have fac2 : (∫ z, (z:ℝ)*((z:ℝ)-1) ∂μ) ≤ 2*r^2 := by
    simp_rw [sqfac]
    exact (fac 1 (by omega)).trans_eq (by ring)
  have hocc := (count_moment_probabilities μ (countLaw_integrable _ _ _ _ _)
    (countLaw_integrable _ _ _ _ _)).1
  rw [mean] at hocc
  have hnorm := gate P Z (blockCounts_independent J p ρ s) hT hr hr'
    (measureReal_nonneg (μ:=μ) (s:={0})) (by linarith only [hocc,fac2]) hL hdL
    (fun b => (transInt b (fun z => (z:ℝ))).trans mean)
    (fun b k hk => (transInt b (fun z => (z.descFactorial (k+1):ℝ))).le.trans (fac k hk))
    (fun b => by
      rw [show Finset.univ.filter (· < b) = Finset.Iio b by ext i; simp]
      exact budget_empty_prefix P μ Z (blockCounts_law J p ρ s) b)
  have hcost : (∫ ω, energy (f ω.2 ω.1) ∂P) ≤ ((1+Γ)/2)*s := by
    let cost := fun ω => ∑ b : Fin B, (Z b ω : ℝ)^2 *
      (budgetWeight d T (b.val*r) (∑ j ∈ Finset.univ.filter (· < b), (Z j ω:ℝ)))^2
    have per (ω) : energy (f ω.2 ω.1) ≤ (s:ℝ)*cost ω := by
      have hz (b : Fin B) := count_eq_blockCounts J s ω b
      simpa only [f,cost,Z,hz] using
        budgetScore_energy d T r (blockCandidates J s ω.2) owner ω.1 (blockCandidates_card J s ω.2)
    calc
      _ ≤ ∫ ω, (s:ℝ)*cost ω ∂P := integral_mono Integrable.of_finite Integrable.of_finite per
      _ ≤ _ := by rw [integral_const_mul,mul_comm ((1+Γ)/2)]; exact mul_le_mul_of_nonneg_left (hnorm.trans hnumb) (Nat.cast_nonneg _)
  have succ (ω) (b : Fin B) (h : blockCounts J s ω ∈ firstUnique b) : success ω.1 (f ω.2 ω.1) s 0 := by
    have h1 := (count_eq_blockCounts J s ω b).trans h.1
    obtain ⟨S,hS⟩ := Finset.card_eq_one.mp h1
    have hcount : S ∈ counted ω.1 (blockCandidates J s ω.2 b) := by simp [hS]
    have hc := blockCandidates_card J s ω.2 b S (Finset.mem_filter.mp hcount).1
    exact budgetScore_success hd T r _ owner ω.1 b S hc.ge (hfam ω.2) (fun j hj =>
      Finset.card_eq_zero.mp ((count_eq_blockCounts J s ω j).trans (h.2 j hj))) hS
  have herror := first_block_failure_of_moments (B:=B) μ hr hr' hBr
    (countLaw_integrable _ _ _ _ _) (countLaw_integrable _ _ _ _ _) mean fac2
  have fail : P.real {ω | ¬success ω.1 (f ω.2 ω.1) s 0} ≤ 4*r := by
    let bad : Set (Fin B → ℕ) := (⋃ b : Fin B, firstUnique b)ᶜ
    have sub : {ω | ¬success ω.1 (f ω.2 ω.1) s 0} ⊆ blockCounts J s ⁻¹' bad := by
      intro ω hω hb
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hb
      exact hω (succ ω b hb)
    apply (measureReal_mono (μ:=P) sub).trans
    change (P (blockCounts J s ⁻¹' bad)).toReal ≤ _
    rw [← Measure.map_apply (blockCounts_law J p ρ s).measurable (.of_discrete : MeasurableSet bad),
      (blockCounts_law J p ρ s).map_eq]
    exact herror
  obtain ⟨R,hfail,henergy⟩ := fix_budget_scores p seed f (by positivity : 0 < 4*r) hΓ hs fail hcost
  exact ⟨f R,hdeg R,henergy,hfail.trans_eq (by ring)⟩

end CliqueSearch
