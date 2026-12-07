import CliqueSearch.HypergraphLower

/-! Finite lower bound for balanced search, with a separately specified quota
in every part, under the product law on all transversal edges. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube Classical
open scoped BigOperators

def partiteSuccess {I V : Type*} [Fintype I] [DecidableEq I] (k : I → ℕ)
    (f : I × V → ((I → V) → Bool) → ℝ) : Set ((I → V) → Bool) :=
  {g | ∃ S : I → Finset V, (∀ i, (S i).card = k i) ∧
    g ∈ absentOn (Fintype.piFinset S) ∧ ∀ i v, v ∈ S i → 1 ≤ f (i,v) g}

def partLabels {I V : Type*} [Fintype V] [DecidableEq I] [DecidableEq V]
    (B : Finset (I × V)) (i : I) : Finset V := Finset.univ.filter (fun v => (i,v) ∈ B)

theorem partite_success_split {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] (p : unitInterval) (B : Finset (I × V)) (k t : I → ℕ)
    (d : ℕ) (hd : 0 < d) (hk : ∀ i, t i + d ≤ k i + 1)
    (f : I × V → ((I → V) → Bool) → ℝ) :
    (edgeLaw (I → V) p).real (partiteSuccess k f) ≤
      (∏ i, ((partLabels B i).card.choose (t i) : ℝ)) * (1-(p:ℝ)) ^ ∏ i, t i +
      (∑ a ∈ Finset.univ \ B, (edgeLaw (I → V) p).real {g | 1 ≤ f a g}) / d := by
  classical
  let μ := edgeLaw (I → V) p
  let H (g : (I → V) → Bool) := (Finset.univ \ B).filter (fun a => 1 ≤ f a g)
  let within := {g | ∃ T ∈ Fintype.piFinset (fun i => (partLabels B i).powersetCard (t i)),
    g ∈ absentOn (Fintype.piFinset T)}
  let outside := {g | (d:ℝ) ≤ ((H g).card : ℝ)}
  have hs : partiteSuccess k f ⊆ within ∪ outside := by
    rintro g ⟨S,hsize,hind,hf⟩
    by_cases h : ∀ i, t i ≤ (S i ∩ partLabels B i).card
    · left
      choose T hsub hcard using fun i => Finset.exists_subset_card_eq (h i)
      refine ⟨T,Fintype.mem_piFinset.mpr (fun i => Finset.mem_powersetCard.mpr
        ⟨(hsub i).trans Finset.inter_subset_right,hcard i⟩),?_⟩
      intro e he
      exact hind e (Fintype.mem_piFinset.mpr fun i => Finset.inter_subset_left
        (hsub i (Fintype.mem_piFinset.mp he i)))
    · right
      obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      let incl : V ↪ I × V := ⟨Prod.mk i,fun _ _ h => (Prod.mk.inj h).2⟩
      have hsub : (S i \ partLabels B i).map incl ⊆ H g := by
        intro a ha
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨hv₁,hv₂⟩ := Finset.mem_sdiff.mp hv
        have hB : (i,v) ∉ B := by simpa [partLabels] using hv₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hB⟩,hf i v hv₁⟩
      have h' := Finset.card_le_card hsub
      rw [Finset.card_map] at h'
      have he := Finset.card_sdiff_add_card_inter (S i) (partLabels B i)
      have := hk i
      have := hsize i
      change (d:ℝ) ≤ ((H g).card:ℝ)
      exact_mod_cast (show d ≤ (H g).card by omega)
  have hE : (∫ g, ((H g).card : ℝ) ∂μ) =
      ∑ a ∈ Finset.univ \ B, μ.real {g | 1 ≤ f a g} := by
    have count (g : (I → V) → Bool) : ((H g).card : ℝ) =
        ∑ a ∈ Finset.univ \ B, ({g | 1 ≤ f a g} : Set _).indicator (fun _ => (1:ℝ)) g := by
      simp [Set.indicator,Finset.sum_boole,H]
    simp_rw [count]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_one]
  have ho : μ.real outside ≤ (∑ a ∈ Finset.univ \ B, μ.real {g | 1 ≤ f a g}) / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
    rw [mul_comm,←hE]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun g => (Nat.cast_nonneg (H g).card : (0:ℝ) ≤ _)) Integrable.of_finite _
  exact ((measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)).trans
    (add_le_add (partite_independent_tail p (partLabels B) t) ho)

theorem partite_polynomial_search_bound {I V : Type*} [Fintype I] [Fintype V]
    [DecidableEq I] [DecidableEq V] (p : unitInterval) (hp : 0 < (p:ℝ))
    (hp' : (p:ℝ) < 1) (D : ℕ) (k t : I → ℕ) (d : ℕ) (hd : 0 < d)
    (hk : ∀ i, t i + d ≤ k i + 1) (P : I × V → MvPolynomial (I → V) ℝ)
    (hdeg : ∀ a, (P a).totalDegree ≤ D) :
    let f := fun a (g : (I → V) → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P a)
    let W := ∑ a, ∫ g, f a g ^ 2 ∂edgeLaw (I → V) p
    let C := ((noiseRadius p)⁻¹ ^ 4)^D
    ∃ B : Finset (I × V), (B.card : ℝ) ≤ C*W*(1+W) ∧
      (edgeLaw (I → V) p).real (partiteSuccess k f) ≤
        (∏ i, ((partLabels B i).card.choose (t i) : ℝ)) * (1-(p:ℝ)) ^ ∏ i, t i +
        (1:ℝ) / d := by
  classical
  intro f W C
  obtain ⟨B,hB,hout⟩ := high_outside_labels p hp hp' D P hdeg
  refine ⟨B,hB,(partite_success_split p B k t d hd hk f).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
  simpa [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), f] using hout

end CliqueSearch.Hypergraph
