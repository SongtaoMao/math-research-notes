import CliqueSearch.HypergraphSelector
import CliqueSearch.Centered

/-! The finite partite construction. The groups use disjoint vertices in the
last part; all other vertices in that part receive score zero. In the earlier
parts the scores are the deterministic indicators of the chosen sets. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory MvPolynomial ProbabilityTheory
open scoped BigOperators

open Classical in
def eligibility {E : Type*} (A : Finset E) (g : E → Bool) : ℕ :=
  if g ∈ absentOn A then 1 else 0

private theorem eligibility_mean {E : Type*} [Fintype E] (p : unitInterval) (A : Finset E) :
    (∫ g, (eligibility A g : ℝ) ∂edgeLaw E p) = (1-(p:ℝ))^A.card := by
  classical
  have feq : (fun g => (eligibility A g : ℝ)) = (absentOn A).indicator (fun _ => (1:ℝ)) := by
    funext g
    by_cases h : g ∈ absentOn A <;> simp [eligibility,h]
  rw [feq, integral_indicator_const _ (absentOn A).toFinite.measurableSet, smul_eq_mul,
    mul_one, prob_absentOn]

/-- One ordered group has an absolute expected squared norm, uniformly in the
number of its vertices and in the probability of testing positive. -/
theorem group_expected_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
      (p : unitInterval) (A : Finset E) (vertices : Fin m ↪ V),
      (∫ g, ∑ t : Fin m, (eval (bitValue g)
        (lastPartScore A vertices ((1-(p:ℝ))^A.card) t))^2 ∂partiteLaw V E p) ≤ K := by
  classical
  obtain ⟨K,hK,gate⟩ := gate_budget_from_factorial_moments
  refine ⟨K,hK,?_⟩
  intro V E _ _ m p A J
  let r := (1 - (p:ℝ)) ^ A.card
  let μ := partiteLaw V E p
  let Z := fun (j : Fin m) (g : V → E → Bool) => eligibility A (g (J j))
  have hr : 0 ≤ r := pow_nonneg (sub_nonneg.mpr p.2.2) _
  have hr' : r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
  have hi : iIndepFun Z μ := iIndepFun.precomp J.injective (iIndepFun_pi
    (μ := fun _ : V => edgeLaw E p) (X := fun _ => eligibility A)
    (fun _ => Measurable.aemeasurable .of_discrete))
  have hm (j : Fin m) : (∫ g, (Z j g : ℝ) ∂μ) = r := by
    have hp := measurePreserving_eval (fun _ : V => edgeLaw E p) (J j)
    change (∫ g, (eligibility A (g (J j)) : ℝ) ∂μ) = (1-(p:ℝ))^A.card
    rw [← eligibility_mean p A]
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (f := fun g => (eligibility A g : ℝ)) .of_discrete)).symm
  have hz (t : ℕ) (ht : 1 < t) (j : Fin m) :
      (∫ g, ((Z j g).descFactorial t : ℝ) ∂μ) = 0 := by
    have zero (g) : (Z j g).descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr
      (lt_of_le_of_lt (by dsimp [Z,eligibility]; split <;> omega : Z j g ≤ 1) ht)
    simp [zero]
  have hbudget := gate μ Z hi r hr hr' hm
    (fun j => (hz 2 (by decide) j).trans_le (by positivity))
    (fun j => (hz 10 (by decide) j).trans_le (by positivity))
  have heval (t) (g : V → E → Bool) :
      eval (bitValue g) (eligiblePoly A (J t)) = (Z t g : ℝ) := by
    rw [eval_eligiblePoly]
    by_cases h : g (J t) ∈ absentOn A <;> simp [Z,eligibility,h]
  have hpref (g : V → E → Bool) (t : Fin m) : eval (bitValue g) (priorPoly A J t) =
      ∑ j ∈ Finset.univ.filter (· < t), (Z j g : ℝ) := by
    simp only [priorPoly,map_sum,heval]
    have hfin : Finset.Iio t = Finset.univ.filter (· < t) := by ext; simp
    rw [hfin]
  simpa only [lastPartScore,map_mul,eval_weightPoly, hpref,heval,mul_pow] using hbudget

/-- The probability that every group produces one score equal to one on an
eligible vertex and only nonpositive scores on all other tested vertices. -/
theorem groups_select_representatives {V E : Type*} [Fintype V] [Fintype E] {k m : ℕ}
    (p : unitInterval) (A : Finset E) (J : Fin k × Fin m ↪ V) (rate : ℝ) :
    1 - k * Real.exp (-(m:ℝ) * (1-(p:ℝ))^A.card) ≤
      (partiteLaw V E p).real {g | ∀ b : Fin k, ∃ t : Fin m,
        g (J (b,t)) ∈ absentOn A ∧
        eval (bitValue g) (lastPartScore A (fun u => J (b,u)) rate t) = 1 ∧
        ∀ u ≠ t, eval (bitValue g) (lastPartScore A (fun v => J (b,v)) rate u) ≤ 0} := by
  classical
  let slots (b : Fin k) : Fin m ↪ V :=
    ⟨fun t => J (b,t),fun _ _ h => (Prod.mk.inj (J.injective h)).2⟩
  let B := fun b => Finset.univ.map (slots b)
  have hc (b) : (B b).card = m := by simp [B]
  have h := all_groups_success p A B m hc
  simp only [Fintype.card_fin] at h
  apply h.trans (measureReal_mono _)
  rintro g hg b
  obtain ⟨_,hv,ha⟩ := hg b
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hv
  exact selects_first_eligible A _ g rate ⟨t,ha⟩

/-- Extend scores on the disjoint groups by zero on all unused last-part vertices. -/
def ambientScores {V E : Type*} {k m : ℕ} (A : Finset E) (J : Fin k × Fin m ↪ V)
    (rate : ℝ) : V → MvPolynomial (V × E) ℝ :=
  Function.extend J (fun bt => lastPartScore A (fun u => J (bt.1,u)) rate bt.2) (fun _ => 0)

@[simp] theorem ambientScores_slot {V E : Type*} {k m : ℕ} (A : Finset E)
    (J : Fin k × Fin m ↪ V) (rate : ℝ) (b : Fin k) (t : Fin m) :
    ambientScores A J rate (J (b,t)) = lastPartScore A (fun u => J (b,u)) rate t :=
  J.injective.extend_apply _ _ _

theorem ambientScores_unused {V E : Type*} {k m : ℕ} (A : Finset E)
    (J : Fin k × Fin m ↪ V) (rate : ℝ) (v : V) (hv : v ∉ Set.range J) :
    ambientScores A J rate v = 0 := Function.extend_apply' _ _ _ hv

theorem ambientScores_degree {V E : Type*} {k m : ℕ} (A : Finset E)
    (J : Fin k × Fin m ↪ V) (rate : ℝ) (v : V) :
    (ambientScores A J rate v).totalDegree ≤ 6 * A.card := by
  classical
  by_cases h : v ∈ Set.range J
  · obtain ⟨⟨b,t⟩,rfl⟩ := h
    rw [ambientScores_slot]
    exact lastPartScore_degree _ _ _ _
  · simp [ambientScores_unused A J rate v h]

/-- Finite form of the balanced construction. The admissible hyperedges have
one vertex in each of the earlier parts `W i` and one last vertex in `V`.
The earlier scores are the indicators of the prescribed sets `A i`.
The final clause states how many vertices are selected in the last part,
that every incident edge into the earlier sets is absent, and that the
scores give zero rounding errors. -/
theorem balanced_partite_construction :
    ∃ K : ℝ, 0 < K ∧ ∀ {r k m : ℕ} {V : Type} [Fintype V]
      {W : Fin r → Type} [∀ i, Fintype (W i)]
      (p : unitInterval) (A : ∀ i, Finset (W i)) (_J : Fin k × Fin m ↪ V),
      let h := ∏ i, (A i).card
      let μ := partiteLaw V (∀ i, W i) p
      ∃ f : V → MvPolynomial (V × (∀ i, W i)) ℝ,
        (∀ v, (f v).totalDegree ≤ 6*h) ∧
        (∫ g, ∑ v, (eval (bitValue g) (f v))^2 ∂μ) ≤ K*k ∧
        1-k*Real.exp (-(m:ℝ)*(1-(p:ℝ))^h) ≤
          μ.real {g | ∃ S : Finset V, S.card = k ∧
            (∀ v ∈ S, (∀ e : ∀ i, W i, (∀ i, e i ∈ A i) → g v e = false) ∧
              eval (bitValue g) (f v) = 1) ∧
            ∀ v ∉ S, eval (bitValue g) (f v) ≤ 0} := by
  classical
  obtain ⟨K,hK,cost⟩ := group_expected_energy
  refine ⟨K,hK,?_⟩
  intro r k m V _ W _ p A J h μ
  let C := Fintype.piFinset A
  have hc : C.card = h := Fintype.card_piFinset _
  let rate := (1-(p:ℝ)) ^ C.card
  let f := ambientScores C J rate
  let slot (b : Fin k) : Fin m ↪ V :=
    ⟨fun t => J (b,t),fun _ _ e => (Prod.mk.inj (J.injective e)).2⟩
  refine ⟨f,fun v => (ambientScores_degree C J rate v).trans_eq (by rw [hc]),?_,?_⟩
  · let z (g : V → (∀ i, W i) → Bool) (v : V) := (eval (bitValue g) (f v))^2
    have eq (g) : (∑ v, z g v) = ∑ b, ∑ t, z g (J (b,t)) := by
      calc
        _ = ∑ v ∈ Finset.univ.map J, z g v := by
          apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro v _ hv
          have hn : v ∉ Set.range J := by simpa using hv
          simp [z,f,ambientScores_unused C J rate v hn]
        _ = ∑ bt : Fin k × Fin m, z g (J bt) := Finset.sum_map _ _ _
        _ = _ := Fintype.sum_prod_type _
    change (∫ g, ∑ v, z g v ∂μ) ≤ _
    simp_rw [eq]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    calc
      _ ≤ ∑ _b : Fin k, K := Finset.sum_le_sum fun b _ => by
        have hh := cost p C (slot b)
        have hslot : (⇑(slot b) : Fin m → V) = (fun u => J (b,u)) := rfl
        rw [hslot] at hh
        dsimp only [z,f,μ,rate]
        simp_rw [ambientScores_slot]
        exact hh
      _ = _ := by simp [mul_comm]
  · rw [← hc]
    apply (groups_select_representatives p C J rate).trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro g hg
    choose pick good one rest using hg
    let emb : Fin k ↪ V := ⟨fun b => J (b,pick b),fun _ _ h => (Prod.mk.inj (J.injective h)).1⟩
    refine ⟨Finset.univ.map emb,by simp,?_,?_⟩
    · intro v hv
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hv
      refine ⟨fun e he => good b e (Fintype.mem_piFinset.mpr he),?_⟩
      change eval (bitValue g) (ambientScores C J rate (J (b,pick b))) = 1
      rw [ambientScores_slot]
      exact one b
    · intro v hv
      by_cases hrange : v ∈ Set.range J
      · obtain ⟨⟨b,t⟩,rfl⟩ := hrange
        have hneq : t ≠ pick b := by
          rintro rfl
          exact hv (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
        simpa [f] using rest b t hneq
      · simp [f,ambientScores_unused C J rate v hrange]

end CliqueSearch.Hypergraph
