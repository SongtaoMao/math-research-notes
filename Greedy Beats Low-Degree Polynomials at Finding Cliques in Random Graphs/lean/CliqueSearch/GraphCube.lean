import CliqueSearch.Model
import CliqueSearch.Degree
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The binomial graph law in edge coordinates -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
namespace CliqueSearch

def graphBits {n : ℕ} (G : Graph n) (e : Edge n) : Bool := by
  classical
  exact decide (e.1 ∈ G.edgeSet)

def graphOfBits {n : ℕ} (x : Edge n → Bool) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬e.IsDiag, x ⟨e,h⟩ = true}

@[simp] theorem graphBits_true {n : ℕ} (G : Graph n) (e : Edge n) :
    graphBits G e = true ↔ e.1 ∈ G.edgeSet := by classical simp [graphBits]

@[simp] theorem mem_graphOfBits {n : ℕ} (x : Edge n → Bool) (e : Edge n) :
    e.1 ∈ (graphOfBits x).edgeSet ↔ x e = true := by
  simp [graphOfBits, SimpleGraph.edgeSet_fromEdgeSet, e.property, Sym2.diagSet]

def graphCubeEquiv (n : ℕ) : Graph n ≃ (Edge n → Bool) where
  toFun := graphBits
  invFun := graphOfBits
  left_inv G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    by_cases h : e.IsDiag
    · have no (G' : Graph n) : e ∉ G'.edgeSet := fun he => G'.edgeSet_subset_compl_diagSet he h
      simp [no]
    · exact (mem_graphOfBits (graphBits G) ⟨e,h⟩).trans (graphBits_true G ⟨e,h⟩)
  right_inv x := by
    funext e
    exact Bool.eq_iff_iff.mpr ((graphBits_true _ _).trans (mem_graphOfBits x e))

local instance graphMeasurableSingletons (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    have h := SimpleGraph.measurable_edgeSet (MeasurableSet.singleton G.edgeSet)
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using h

theorem graph_atom {n : ℕ} (p : unitInterval) (G : Graph n) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G} = BiasedCube.atom (p:ℝ) (graphBits G) := by
  classical
  let inc (e : Edge n) := e.1 ∈ G.edgeSet
  have cin : (Finset.univ.filter inc).card = G.edgeSet.ncard := by
    rw [← Fintype.card_subtype, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact { toFun e := ⟨e.1.1,e.2⟩
            invFun e := ⟨⟨e.1, G.edgeSet_subset_compl_diagSet e.2⟩,e.2⟩
            left_inv _ := rfl
            right_inv _ := rfl }
  have cedge : Fintype.card (Edge n) = n.choose 2 := by
    simpa only [Fintype.card_fin] using (Sym2.card_subtype_not_diag (α := Fin n))
  have cout : (Finset.univ.filter (fun e => ¬ inc e)).card = n.choose 2 - G.edgeSet.ncard := by
    rw [← Fintype.card_subtype (fun e => ¬ inc e), Fintype.card_subtype_compl inc, cedge,
      Fintype.card_subtype inc, cin]
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold BiasedCube.atom
  simp only [BiasedCube.weight, graphBits_true, Finset.prod_ite, Finset.prod_const]
  rw [cin,cout]

/-- The individual unordered edge indicators are jointly independent Bernoulli variables. -/
theorem map_graphBits {n : ℕ} (p : unitInterval) :
    (SimpleGraph.binomialRandom (Fin n) p).map graphBits =
      Measure.pi (fun _ : Edge n => bernoulliMeasure true false p) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton _)]
  have pre : graphBits ⁻¹' ({x} : Set (Edge n → Bool)) = {graphOfBits x} := by
    ext G
    exact (graphCubeEquiv n).eq_symm_apply.symm
  rw [pre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, graph_atom, Measure.pi_singleton, ENNReal.toReal_prod]
  change BiasedCube.atom (p:ℝ) ((graphCubeEquiv n) ((graphCubeEquiv n).symm x)) = _
  rw [Equiv.apply_symm_apply]
  apply Finset.prod_congr rfl
  intro e _
  cases x e <;>
    simp [BiasedCube.weight, bernoulliMeasure_apply p (MeasurableSet.singleton _)]

/-- Graph expectation agrees exactly with the finite product expectation in Fourier coordinates. -/
theorem integral_eq_cube_mean {n : ℕ} (p : unitInterval) (f : Graph n → ℝ) :
    ∫ G, f G ∂SimpleGraph.binomialRandom (Fin n) p =
      BiasedCube.mean (p:ℝ) (fun x => f (graphOfBits x)) := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, graph_atom, BiasedCube.mean]
  let g (x : Edge n → Bool) := BiasedCube.atom (p:ℝ) x * f (graphOfBits x)
  calc
    _ = ∑ G : Graph n, g (graphCubeEquiv n G) := by
      apply Finset.sum_congr rfl
      intro G _
      change _ = BiasedCube.atom (p:ℝ) (graphBits G) * f ((graphCubeEquiv n).symm (graphCubeEquiv n G))
      rw [Equiv.symm_apply_apply]
    _ = _ := (graphCubeEquiv n).sum_comp g

@[simp] theorem edgeValue_graphOfBits {n : ℕ} (x : Edge n → Bool) (e : Edge n) :
    edgeValue (graphOfBits x) e = BiasedCube.bit (x e) := by
  classical
  simp [edgeValue,BiasedCube.bit]

/-- The degree bound applies to every coordinate of a score in the graph model. -/
theorem graph_influence_le_degree {n D : ℕ} {f : Score n} (h : HasDegree D f)
    (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1) (i : Fin n) :
    BiasedCube.fourierInfluence (p:ℝ) (fun x => f (graphOfBits x) i) ≤
      (D : ℝ) * ∫ G, (f G i)^2 ∂SimpleGraph.binomialRandom (Fin n) p := by
  obtain ⟨P,hP,heval⟩ := h i
  have hx (x : Edge n → Bool) : f (graphOfBits x) i =
      MvPolynomial.eval (fun e => BiasedCube.bit (x e)) P := by
    rw [←heval, show edgeValue (graphOfBits x) = (fun e => BiasedCube.bit (x e)) from
      funext (edgeValue_graphOfBits x)]
  rw [integral_eq_cube_mean]
  simpa only [hx] using BiasedCube.fourierInfluence_le_degree hp h1 P hP

/-- Summing over vertices gives the vector-valued degree–influence inequality. -/
theorem graph_totalInfluence_le_degree {n D : ℕ} {f : Score n} (h : HasDegree D f)
    (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ) < 1) :
    (∑ i, BiasedCube.fourierInfluence (p:ℝ) (fun x => f (graphOfBits x) i)) ≤
      (D : ℝ) * ∫ G, energy (f G) ∂SimpleGraph.binomialRandom (Fin n) p := by
  calc
    _ ≤ ∑ i, (D : ℝ) * ∫ G, (f G i)^2 ∂SimpleGraph.binomialRandom (Fin n) p :=
      Finset.sum_le_sum fun i _ => graph_influence_le_degree h p hp h1 i
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [energy, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

end CliqueSearch
