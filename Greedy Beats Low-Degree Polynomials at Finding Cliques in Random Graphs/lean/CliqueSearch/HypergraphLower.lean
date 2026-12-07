import CliqueSearch.HypergraphLabels
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite lower bound for polynomial search in the ordinary uniform
hypergraph. Split a successful set according to which of its vertices have
a large second moment. The bound retains the exact first moment tail. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open MeasureTheory BiasedCube Classical
open scoped BigOperators

def uniformSuccess {V : Type*} (r s : ℕ) (f : V → (UniformEdge V r → Bool) → ℝ) :
    Set (UniformEdge V r → Bool) :=
  {g | ∃ S : Finset V, S.card = s ∧ g ∈ absentOn (inducedEdges S r) ∧ ∀ i ∈ S, 1 ≤ f i g}

theorem uniform_success_split {V : Type*} [Fintype V] (r s t : ℕ) (p : unitInterval)
    (B : Finset V) (f : V → (UniformEdge V r → Bool) → ℝ) (ht : t ≤ s) :
    (edgeLaw (UniformEdge V r) p).real (uniformSuccess r s f) ≤
      B.card.choose t * (1-(p:ℝ)) ^ t.choose r +
      (∑ i ∈ Finset.univ \ B, (edgeLaw (UniformEdge V r) p).real {g | 1 ≤ f i g}) /
        (s-t+1 : ℕ) := by
  classical
  let μ := edgeLaw (UniformEdge V r) p
  let H (g : UniformEdge V r → Bool) := (Finset.univ \ B).filter (fun i => 1 ≤ f i g)
  let within := {g | ∃ T ∈ B.powersetCard t, g ∈ absentOn (inducedEdges T r)}
  let outside := {g | ((s-t+1 : ℕ) : ℝ) ≤ ((H g).card : ℝ)}
  have hsub : uniformSuccess r s f ⊆ within ∪ outside := by
    rintro g ⟨S,hS,hind,hhigh⟩
    by_cases enough : t ≤ (S ∩ B).card
    · left
      obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq enough
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨hT.trans Finset.inter_subset_right,hcard⟩,?_⟩
      intro e he
      apply hind e
      exact Finset.mem_subtype.mpr (Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp (Finset.mem_subtype.mp he)).1.trans
          (hT.trans Finset.inter_subset_left),e.2⟩)
    · right
      have hs : S \ B ⊆ H g := by
        intro i hi
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h2⟩,hhigh _ h1⟩
      have hc := Finset.card_le_card hs
      have hid := Finset.card_sdiff_add_card_inter S B
      change ((s-t+1 : ℕ) : ℝ) ≤ ((H g).card : ℝ)
      exact_mod_cast (show s-t+1 ≤ (H g).card by omega)
  have hE : (∫ g, ((H g).card : ℝ) ∂μ) =
      ∑ i ∈ Finset.univ \ B, μ.real {g | 1 ≤ f i g} := by
    have count (g : UniformEdge V r → Bool) : ((H g).card : ℝ) =
        ∑ i ∈ Finset.univ \ B, ({g | 1 ≤ f i g} : Set _).indicator (fun _ => (1:ℝ)) g := by
      simp [Set.indicator,Finset.sum_boole,H]
    simp_rw [count]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
  have hz : 0 < ((s-t+1 : ℕ) : ℝ) := by positivity
  have ho : μ.real outside ≤
      (∑ i ∈ Finset.univ \ B, μ.real {g | 1 ≤ f i g}) / ((s-t+1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hz).mpr
    rw [mul_comm,←hE]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun g => (Nat.cast_nonneg (H g).card : (0:ℝ) ≤ _)) Integrable.of_finite _
  exact ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add (uniform_independent_tail r t p B) ho)

/-- An explicit finite guarantee, requiring only the polynomial representation and
the true norm of the input scores. A smaller target size `t` is arbitrary. -/
theorem uniform_polynomial_search_bound {V : Type*} [Fintype V]
    (r s t D : ℕ) (ht : t ≤ s) (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (P : V → MvPolynomial (UniformEdge V r) ℝ) (hd : ∀ i, (P i).totalDegree ≤ D) :
    let f := fun i (g : UniformEdge V r → Bool) => MvPolynomial.eval (fun e => bit (g e)) (P i)
    let W := ∑ i, ∫ g, f i g ^ 2 ∂edgeLaw (UniformEdge V r) p
    let C := ((noiseRadius p)⁻¹ ^ 4)^D
    ∃ B : Finset V, (B.card : ℝ) ≤ C*W*(1+W) ∧
      (edgeLaw (UniformEdge V r) p).real (uniformSuccess r s f) ≤
        B.card.choose t * (1-(p:ℝ)) ^ t.choose r + (1 : ℝ) / ((s-t+1 : ℕ) : ℝ) := by
  classical
  intro f W C
  obtain ⟨B,hB,hout⟩ := high_outside_labels p hp hp' D P hd
  exact ⟨B,hB,(uniform_success_split r s t p B f ht).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hout (Nat.cast_nonneg _)))⟩

end CliqueSearch.Hypergraph
