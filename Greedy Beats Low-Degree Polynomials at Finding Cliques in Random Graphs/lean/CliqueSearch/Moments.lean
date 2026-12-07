import CliqueSearch.Overlap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Counting ordered lists of distinct successful candidates in one block. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory
open scoped BigOperators ENNReal

private def extendCandidates {α : Type*} [DecidableEq α] (U : Finset α)
    (w : Finset α → ℝ) (T : Finset α) : ℕ → ℝ
  | 0 => w T
  | k+1 => ∑ x ∈ U \ T, extendCandidates U w (insert x T) k

private theorem extendCandidates_le {α : Type*} [DecidableEq α] (U : Finset α)
    (w : Finset α → ℝ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ)
    (hstep : ∀ T ⊆ U, T.card < N → ∑ x ∈ U \ T, w (insert x T) ≤ c*w T)
    (T : Finset α) (hT : T ⊆ U) (k : ℕ) (hk : T.card+k ≤ N) :
    extendCandidates U w T k ≤ c^k * w T := by
  induction k generalizing T with
  | zero => simp [extendCandidates]
  | succ k ih =>
    calc
      _ ≤ ∑ x ∈ U \ T, c^k * w (insert x T) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxU, hxT⟩ := Finset.mem_sdiff.mp hx
        apply ih _ (Finset.insert_subset hxU hT)
        rw [Finset.card_insert_of_notMem hxT]
        omega
      _ = c^k * ∑ x ∈ U \ T, w (insert x T) := (Finset.mul_sum ..).symm
      _ ≤ c^k * (c*w T) := mul_le_mul_of_nonneg_left (hstep T hT (by omega)) (pow_nonneg hc _)
      _ = _ := by ring

private theorem extendCandidates_indicator {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (T : Finset α) (k : ℕ) :
    extendCandidates U (fun R => if R ⊆ A then 1 else 0) T k =
      if T ⊆ A then ((A.card-T.card).descFactorial k : ℝ) else 0 := by
  induction k generalizing T with
  | zero => simp [extendCandidates]
  | succ k ih =>
    simp only [extendCandidates, ih]
    by_cases hT : T ⊆ A
    · rw [if_pos hT]
      have per (x : α) (hx : x ∈ U \ T) :
          (if insert x T ⊆ A then ((A.card - (insert x T).card).descFactorial k : ℝ) else 0) =
          if x ∈ A \ T then ((A.card-T.card-1).descFactorial k : ℝ) else 0 := by
        have hxt := (Finset.mem_sdiff.mp hx).2
        simp [Finset.insert_subset_iff, hT, hxt, Nat.sub_sub]
      rw [Finset.sum_congr rfl per]
      have hfilter : (U \ T).filter (· ∈ A \ T) = A \ T := by
        ext x; constructor
        · intro hx; exact (Finset.mem_filter.mp hx).2
        · intro hx; obtain ⟨ha, ht⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hAU ha, ht⟩, hx⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilter]
      rw [Finset.card_sdiff_of_subset hT]
      generalize (A.card - T.card) = z
      cases z with
      | zero => simp
      | succ z => rw [Nat.succ_descFactorial_succ]; simp
    · simp [Finset.insert_subset_iff, hT]

/-- For an arbitrary random subset Z of a finite candidate family, the
    factorial moment counts ordered successful lists of distinct candidates.
    A bound on the probability of a one-candidate extension iterates. -/
theorem factorial_moments_of_extensions {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Finset α) (Z : Ω → Finset α)
    (hZ : ∀ ω, Z ω ⊆ U) (hm : ∀ T : Finset α, MeasurableSet {ω | T ⊆ Z ω})
    (N : ℕ) {c r : ℝ} (hc : 0 ≤ c)
    (first : ∑ x ∈ U, ν.real {ω | x ∈ Z ω} ≤ r)
    (extend : ∀ T ⊆ U, T.card < N →
      ∑ x ∈ U \ T, ν.real {ω | insert x T ⊆ Z ω} ≤ c*ν.real {ω | T ⊆ Z ω})
    (k : ℕ) (hk : k+1 ≤ N) :
    (∫ ω, ((Z ω).card.descFactorial (k+1) : ℝ) ∂ν) ≤ r*c^k := by
  classical
  let w := fun T : Finset α => ν.real {ω | T ⊆ Z ω}
  let I := fun ω (T : Finset α) => if T ⊆ Z ω then (1:ℝ) else 0
  have integ (k : ℕ) (T : Finset α) :
      Integrable (fun ω => extendCandidates U (I ω) T k) ν ∧
      ∫ ω, extendCandidates U (I ω) T k ∂ν = extendCandidates U w T k := by
    induction k generalizing T with
    | zero =>
      have heq : (fun ω => I ω T) = Set.indicator {ω | T ⊆ Z ω} (1 : Ω → ℝ) := by
        ext ω; simp [I, Set.indicator]
      simp only [extendCandidates, heq]
      exact ⟨(integrable_const (1:ℝ)).indicator (hm T), integral_indicator_one (hm T)⟩
    | succ k ih =>
      simp only [extendCandidates]
      refine ⟨integrable_finsetSum _ (fun x _ => (ih (insert x T)).1), ?_⟩
      rw [integral_finsetSum _ (fun x _ => (ih (insert x T)).1)]
      exact Finset.sum_congr rfl (fun x _ => (ih (insert x T)).2)
  have hrepr (ω : Ω) : extendCandidates U (I ω) ∅ (k+1) = ((Z ω).card.descFactorial (k+1) : ℝ) := by
    simpa [I] using extendCandidates_indicator U (Z ω) (hZ ω) ∅ (k+1)
  simp_rw [← hrepr]
  rw [(integ (k+1) ∅).2, extendCandidates, Finset.sdiff_empty]
  calc
    _ ≤ ∑ x ∈ U, c^k*w {x} := by
      apply Finset.sum_le_sum
      intro x hx
      simpa using extendCandidates_le U w hc N extend {x} (by simpa using hx) k (by simpa [add_comm] using hk)
    _ = c^k * ∑ x ∈ U, ν.real {ω | x ∈ Z ω} := by simp [w, Finset.mul_sum]
    _ ≤ r*c^k := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left first (pow_nonneg hc _)

/-- The retention coins are independent of the graph and of each other. -/
def retentionLaw {n : ℕ} (p ρ : unitInterval) (U : Finset (Finset (Fin n))) :=
  jointLaw n p (ProbabilityTheory.setBernoulli (↑U : Set (Finset (Fin n))) ρ)

open Classical in
def retainedCliques {n : ℕ} (U : Finset (Finset (Fin n)))
    (ω : Graph n × Set (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter (fun S => S ∈ ω.2 ∧ ω.1.IsClique (S : Set (Fin n)))

private theorem prob_retained {α : Type*} (ρ : unitInterval) (U T : Finset α) (hT : T ⊆ U) :
    ProbabilityTheory.setBernoulli (↑U : Set α) ρ {R | ∀ x ∈ T, x ∈ R} =
      (unitInterval.toNNReal ρ : ℝ≥0∞)^T.card := by
  classical
  rw [ProbabilityTheory.setBernoulli_apply']
  have cylinder : (fun f : α → Prop => {x | f x}) ⁻¹' {R : Set α | ∀ x ∈ T, x ∈ R} =
      Set.pi (↑T : Set α) (fun _ => {True}) := by ext f; simp
  rw [cylinder, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.singleton _]
  calc
    _ = ∏ _x ∈ T, (unitInterval.toNNReal ρ : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [hT hx, Measure.add_apply, Measure.smul_apply]
    _ = _ := by simp

/-- Joint probability of any list of retained cliques. Shared edges appear
    exactly once in the exponent of p. -/
theorem prob_retained_cliques {n : ℕ} (p ρ : unitInterval) (U T : Finset (Finset (Fin n)))
    (hT : T ⊆ U) :
    (retentionLaw p ρ U).real {ω | T ⊆ retainedCliques U ω} =
      (p : ℝ)^(T.biUnion cliquePairs).card * (ρ : ℝ)^T.card := by
  classical
  have joint : {ω | T ⊆ retainedCliques U ω} =
      containsEdges (T.biUnion cliquePairs) ×ˢ {R | ∀ x ∈ T, x ∈ R} := by
    ext ⟨G,R⟩
    constructor
    · intro h
      have hs S (hS : S ∈ T) := (Finset.mem_filter.mp (h hS)).2
      refine ⟨?_, fun S hS => (hs S hS).1⟩
      intro e he
      obtain ⟨S,hS,heS⟩ := Finset.mem_biUnion.mp he
      have hc : G ∈ containsEdges (cliquePairs S) := by
        rw [contains_cliquePairs]; exact (hs S hS).2
      exact hc e heS
    · rintro ⟨he,hr⟩ S hS
      apply Finset.mem_filter.mpr
      refine ⟨hT hS, hr S hS, ?_⟩
      change G ∈ {G : Graph n | G.IsClique (S : Set (Fin n))}
      rw [← contains_cliquePairs]
      exact fun e heS => he e (Finset.mem_biUnion.mpr ⟨S,hS,heS⟩)
  have hnd (e) (he : e ∈ T.biUnion cliquePairs) : ¬e.IsDiag := by
    obtain ⟨S, _, heS⟩ := Finset.mem_biUnion.mp he; exact cliquePairs_nondiag heS
  rw [Measure.real, joint, retentionLaw, jointLaw, Measure.prod_prod,
    prob_containsEdges p _ hnd, prob_retained ρ U T hT]
  simp

/-- Probability of extending a list by one previously untested candidate,
    including its independent retention probability. -/
theorem retained_cliques_extension {n : ℕ} (p ρ : unitInterval) (U T : Finset (Finset (Fin n)))
    (S A : Finset (Fin n)) (hT : T ⊆ U) (hSU : S ∈ U) (hST : S ∉ T)
    (hA : ∀ R ∈ T, R ⊆ A) :
    (retentionLaw p ρ U).real {ω | insert S T ⊆ retainedCliques U ω} ≤
      (retentionLaw p ρ U).real {ω | T ⊆ retainedCliques U ω} * ρ *
        (p : ℝ)^(S.card.choose 2 - (S∩A).card.choose 2) := by
  classical
  let F := T.biUnion cliquePairs
  have hF : F ⊆ cliquePairs A := by
    intro e he
    obtain ⟨R,hR,heR⟩ := Finset.mem_biUnion.mp he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨⟨hi,hj⟩,hij⟩ := (mk_mem_cliquePairs _ _ _).mp heR
      exact (mk_mem_cliquePairs _ _ _).mpr ⟨⟨hA R hR hi,hA R hR hj⟩,hij⟩
  let d := S.card.choose 2 - (S∩A).card.choose 2
  have hpow : (p : ℝ)^(cliquePairs S ∪ F).card ≤ (p : ℝ)^(F.card+d) := by
    apply pow_le_pow_of_le_one p.2.1 p.2.2
    rw [Finset.union_comm]; exact forced_union_card A S F hF
  rw [prob_retained_cliques p ρ U (insert S T) (Finset.insert_subset hSU hT),
    prob_retained_cliques p ρ U T hT, Finset.biUnion_insert, Finset.card_insert_of_notMem hST]
  calc
    _ ≤ (p : ℝ)^(F.card+d) * (ρ : ℝ)^(T.card+1) :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg ρ.2.1 _)
    _ = _ := by rw [pow_add, pow_succ]; dsimp [F,d]; ring

theorem retained_cliques_first_moment {n s : ℕ} (p ρ : unitInterval) (V : Finset (Fin n)) :
    (∫ ω, ((retainedCliques (V.powersetCard s) ω).card : ℝ)
      ∂retentionLaw p ρ (V.powersetCard s)) = V.card.choose s * (p : ℝ)^(s.choose 2) * ρ := by
  classical
  let U := V.powersetCard s
  let ν := retentionLaw p ρ U
  have : IsProbabilityMeasure ν := by dsimp [ν, retentionLaw, jointLaw]; infer_instance
  let E := fun S : Finset (Fin n) => {ω | {S} ⊆ retainedCliques U ω}
  have hmeas (S) : MeasurableSet (E S) := by
    by_cases h : S ∈ U
    · have heq : E S = {G : Graph n | G.IsClique (S : Set (Fin n))} ×ˢ {R : Set (Finset (Fin n)) | S ∈ R} := by
        ext ω; simp [E, retainedCliques, h, and_comm]
      rw [heq, ← contains_cliquePairs]
      exact (measurableSet_containsEdges _).prod (measurableSet_setOfPred.mpr (measurable_set_mem S))
    · have he : E S = ∅ := by ext ω; simp [E, retainedCliques, h]
      simp [he]
  have ecard (ω : Graph n × Set (Finset (Fin n))) : ((retainedCliques U ω).card : ℝ) =
      ∑ S ∈ U, (E S).indicator (1 : Graph n × Set (Finset (Fin n)) → ℝ) ω := by
    calc
      _ = ∑ S ∈ U, if S ∈ ω.2 ∧ ω.1.IsClique (S : Set (Fin n)) then (1:ℝ) else 0 := by
        simp [retainedCliques, Finset.sum_boole]
      _ = _ := by
        apply Finset.sum_congr rfl; intro S hS
        simp [E, retainedCliques, hS, Set.indicator]
  change (∫ ω, ((retainedCliques U ω).card : ℝ) ∂ν) = _
  simp_rw [ecard]
  rw [integral_finsetSum U (μ := ν)
    (f := fun S => (E S).indicator (1 : Graph n × Set (Finset (Fin n)) → ℝ))
    (fun i _ => (integrable_const (1:ℝ)).indicator (hmeas i))]
  calc
    _ = ∑ _S ∈ U, (p : ℝ)^(s.choose 2) * ρ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [integral_indicator_one (hmeas S), show ν.real (E S) = _ from
        prob_retained_cliques p ρ U {S} (by simpa using hS)]
      simp [card_cliquePairs, (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp [U]; ring

/-- Factorial moments through any fixed order L, under its finite overlap condition. -/
theorem block_factorial_moments_upto {n s L : ℕ} (p ρ : unitInterval) (V : Finset (Fin n))
    (hs0 : 0 < s) (hs : s ≤ V.card) (q : ℝ) (hq : 0 ≤ q)
    (hbudget : 1 ≤ (p : ℝ)^(s.choose 2)*q^s)
    (hsmall : (L:ℝ)*(s:ℝ)*s*q ≤ (V.card : ℝ)/2) (k : ℕ) (hk : k+1 ≤ L) :
    let r := (V.card.choose s : ℝ)*(p : ℝ)^(s.choose 2)*ρ
    (∫ ω, ((retainedCliques (V.powersetCard s) ω).card.descFactorial (k+1) : ℝ)
       ∂retentionLaw p ρ (V.powersetCard s)) ≤ r*(2*r)^k := by
  classical
  let U := V.powersetCard s
  let ν := retentionLaw p ρ U
  let Z := retainedCliques U
  let r := (V.card.choose s : ℝ)*(p : ℝ)^(s.choose 2)*ρ
  have : IsProbabilityMeasure ν := by dsimp [ν,retentionLaw,jointLaw]; infer_instance
  have nonneg : 0 ≤ r := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)) ρ.2.1
  have hZ : ∀ ω, Z ω ⊆ U := fun _ => Finset.filter_subset ..
  have hm (T : Finset (Finset (Fin n))) : MeasurableSet {ω | T ⊆ Z ω} := by
    have heq : {ω | T ⊆ Z ω} =
        ⋂ S ∈ T, {ω : Graph n × Set (Finset (Fin n)) | S ∈ U ∧ S ∈ ω.2 ∧ ω.1.IsClique (S : Set (Fin n))} := by
      ext ω; simp [Z, retainedCliques, Finset.subset_iff]
    rw [heq]
    apply MeasurableSet.biInter T.finite_toSet.countable
    intro S _
    by_cases hu : S ∈ U
    · simp only [hu, true_and]
      exact ((measurable_set_mem S).comp measurable_snd).setOf.inter <|
        (contains_cliquePairs S ▸ measurableSet_containsEdges (cliquePairs S)).preimage measurable_fst
    · simp [hu]
  change (∫ ω, ((Z ω).card.descFactorial (k+1) : ℝ) ∂ν) ≤ r*(2*r)^k
  apply factorial_moments_of_extensions ν U Z hZ hm L (by positivity) _ _ k hk
  · calc
      _ = ∑ _S ∈ U, (p : ℝ)^(s.choose 2)*ρ := by
        apply Finset.sum_congr rfl
        intro S hS
        have h := prob_retained_cliques p ρ U {S} (by simpa using hS)
        simpa [ν,Z,card_cliquePairs,(Finset.mem_powersetCard.mp hS).2] using h
      _ ≤ _ := by simp [r,U]; linarith
  · intro T hT hlen
    let A := T.biUnion id
    have cover (R) (hR : R ∈ T) : R ⊆ A := fun v hv => Finset.mem_biUnion.mpr ⟨R,hR,hv⟩
    have hAV : A ⊆ V := by
      intro v hv
      obtain ⟨R,hR,hvR⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_powersetCard.mp (hT hR)).1 hvR
    have cardA : A.card ≤ L*s := calc
      _ ≤ ∑ R ∈ T, R.card := Finset.card_biUnion_le
      _ = T.card*s := by
        rw [Finset.sum_congr rfl (fun R hR => (Finset.mem_powersetCard.mp (hT hR)).2)]
        simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have cardR : (A.card:ℝ) ≤ (L:ℝ)*s := by exact_mod_cast cardA
    have small : (A.card:ℝ)*s*q ≤ (V.card:ℝ)/2 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cardR (Nat.cast_nonneg _)) hq).trans hsmall
    let w := ν.real {ω | T ⊆ Z ω}
    let a := w*ρ*(p:ℝ)^(s.choose 2)
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg measureReal_nonneg ρ.2.1) (pow_nonneg p.2.1 _)
    have ext (S) (hS : S ∈ U \ T) : ν.real {ω | insert S T ⊆ Z ω} ≤ a*q^(S∩A).card := by
      obtain ⟨hSU,hST⟩ := Finset.mem_sdiff.mp hS
      have hc := (Finset.mem_powersetCard.mp hSU).2
      have h1 := retained_cliques_extension p ρ U T S A hT hSU hST cover
      rw [hc] at h1
      have ht : (S∩A).card ≤ s := hc ▸ Finset.card_le_card Finset.inter_subset_left
      have h2 := overlap_penalty hs0 ht (p:ℝ) q p.2.1 p.2.2 hq hbudget
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg measureReal_nonneg ρ.2.1)).trans_eq
        (mul_assoc _ _ _).symm)
    calc
      _ ≤ ∑ S ∈ U \ T, a*q^(S∩A).card := Finset.sum_le_sum ext
      _ ≤ ∑ S ∈ U, a*q^(S∩A).card := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg ha (pow_nonneg hq _))
      _ ≤ a*(2*(V.card.choose s:ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_overlap_powers V A hAV hs (hs0.trans_le hs) q hq small) ha
      _ = _ := by dsimp [a,w,r]; ring

/-- The specialization used by the degree-six construction. -/
theorem block_factorial_moments {n s : ℕ} (p ρ : unitInterval) (V : Finset (Fin n))
    (hs0 : 0 < s) (hs : s ≤ V.card) (q : ℝ) (hq : 0 ≤ q)
    (hbudget : 1 ≤ (p : ℝ)^(s.choose 2)*q^s)
    (hsmall : 10*(s:ℝ)*s*q ≤ (V.card : ℝ)/2) (k : ℕ) (hk : k+1 ≤ 10) :
    let r := (V.card.choose s : ℝ)*(p : ℝ)^(s.choose 2)*ρ
    (∫ ω, ((retainedCliques (V.powersetCard s) ω).card.descFactorial (k+1) : ℝ)
       ∂retentionLaw p ρ (V.powersetCard s)) ≤ r*(2*r)^k :=
  block_factorial_moments_upto (L:=10) p ρ V hs0 hs q hq hbudget hsmall k hk

/-- The first and tenth factorial moments suffice to bound the tenth ordinary
    moment. This coarse absolute constant avoids Stirling numbers. -/
theorem tenth_power_le_factorial (z : ℕ) :
    z^10 ≤ 18^9*z + 2^10*z.descFactorial 10 := by
  by_cases hz : z ≤ 18
  · have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_left hz 9)
    exact h.trans (Nat.le_add_right _ _)
  · have h := Nat.pow_le_pow_left (show z ≤ 2*(z+1-10) by omega) 10
    rw [mul_pow] at h
    exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial z 10))).trans
      (Nat.le_add_left _ _)

end CliqueSearch
