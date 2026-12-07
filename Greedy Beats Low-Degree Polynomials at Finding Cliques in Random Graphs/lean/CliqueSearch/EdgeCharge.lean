import CliqueSearch.EndpointRows

/-! # Charging conditional row influences to individual graph edges -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch.BiasedCube
variable {E : Type*} [DecidableEq E]

theorem join_update_left (P : E → Prop) [DecidablePred P] (x : Subtype P → Bool)
    (y : {e // ¬P e} → Bool) (i : Subtype P) (b : Bool) :
    joinBits P (Function.update x i b) y = Function.update (joinBits P x y) i.1 b := by
  funext k
  by_cases hk : k = i.1
  · subst k
    simp [joinBits,Equiv.piEquivPiSubtypeProd,i.property]
  · rw [Function.update_of_ne hk]
    by_cases h : P k
    · have hn : (⟨k,h⟩ : Subtype P) ≠ i := fun he => hk (congrArg Subtype.val he)
      simp [joinBits,Equiv.piEquivPiSubtypeProd,h,Function.update_of_ne hn]
    · simp [joinBits,Equiv.piEquivPiSubtypeProd,h]

theorem join_update_right (P : E → Prop) [DecidablePred P] (x : Subtype P → Bool)
    (y : {e // ¬P e} → Bool) (i : {e // ¬P e}) (b : Bool) :
    joinBits P x (Function.update y i b) = Function.update (joinBits P x y) i.1 b := by
  funext k
  by_cases hk : k = i.1
  · subst k
    simp [joinBits,Equiv.piEquivPiSubtypeProd,i.property]
  · rw [Function.update_of_ne hk]
    by_cases h : P k
    · simp [joinBits,Equiv.piEquivPiSubtypeProd,h]
    · have hn : (⟨k,h⟩ : {e // ¬P e}) ≠ i := fun he => hk (congrArg Subtype.val he)
      simp [joinBits,Equiv.piEquivPiSubtypeProd,h,Function.update_of_ne hn]

theorem paste_update_other (e : E) (x : {i // i ≠ e} → Bool) (i : {k // k ≠ e}) (a b : Bool) :
    paste e (Function.update x i b) a = Function.update (paste e x a) i.1 b := by
  funext k
  by_cases hk : k = i.1
  · subst k
    simp [paste,i.property]
  · rw [Function.update_of_ne hk]
    by_cases h : k = e
    · simp [paste,h]
    · have hn : (⟨k,h⟩ : {k // k ≠ e}) ≠ i := fun he => hk (congrArg Subtype.val he)
      simp [paste,h,Function.update_of_ne hn]

end CliqueSearch.BiasedCube
namespace CliqueSearch
open BiasedCube

def changeEdge {n : ℕ} (G : Graph n) (d : Edge n) (b : Bool) : Graph n :=
  graphOfBits (Function.update (graphBits G) d b)

def edgeDifference {n : ℕ} (f : Graph n → ℝ) (d : Edge n) (G : Graph n) : ℝ :=
  f (changeEdge G d true) - f (changeEdge G d false)

def graphEdgeInfluence {n : ℕ} (p : unitInterval) (d : Edge n) (f : Graph n → ℝ) : ℝ :=
  (p:ℝ)*(1-p) * ∫ G, (edgeDifference f d G)^2 ∂SimpleGraph.binomialRandom (Fin n) p

private theorem bits_graph {n : ℕ} (x : Edge n → Bool) : graphBits (graphOfBits x) = x :=
  (graphCubeEquiv n).right_inv x

private theorem changeEdge_first {n : ℕ} (e : Edge n) (i j : Fin n)
    (x y z) (d : FirstRow e i) (b : Bool) :
    endpointGraph e i j (Function.update x d b) y z =
      changeEdge (endpointGraph e i j x y z) d.1.1 b := by
  unfold changeEdge endpointGraph
  rw [join_update_left,paste_update_other,bits_graph]

private theorem changeEdge_second {n : ℕ} (e : Edge n) (i j : Fin n)
    (x y z) (d : SecondRow e i j) (b : Bool) :
    endpointGraph e i j x (Function.update y d b) z =
      changeEdge (endpointGraph e i j x y z) d.1.1.1 b := by
  unfold changeEdge endpointGraph
  rw [join_update_left,join_update_right,paste_update_other,bits_graph]

/-- On nonnegative functions the conditioned expectation costs at most the
reciprocal probability of the specified missing edge. -/
theorem restricted_graph_average_le {n : ℕ} (p : unitInterval) (e : Edge n) (i j : Fin n)
    (f : Graph n → ℝ) (hf : ∀ G, 0 ≤ f G) :
    (1-(p:ℝ)) * mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ)
      (fun z => f (endpointGraph e i j x y z)))) ≤ ∫ G, f G ∂SimpleGraph.binomialRandom (Fin n) p := by
  rw [← integral_on_absent_edge,integral_eq_cube_mean,integral_eq_cube_mean]
  apply expect_le p.2.1 p.2.2
  intro x
  split
  · exact hf _
  · exact le_rfl

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

set_option maxHeartbeats 500000 in
private theorem charge_row {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (G : (I → Bool) → (J → Bool) → (K → Bool) → Graph n) (edge : J → Edge n)
    (change : ∀ x y z d b, G x (Function.update y d b) z = changeEdge (G x y z) (edge d) b)
    (contract : ∀ (f : Graph n → ℝ), (∀ H, 0 ≤ f H) → (1-(p:ℝ)) *
      mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ) (fun z => f (G x y z)))) ≤
      ∫ H, f H ∂SimpleGraph.binomialRandom (Fin n) p) (f : Graph n → ℝ) :
    (1-(p:ℝ)) * rowInfluence (p:ℝ) (fun x y => mean (p:ℝ) (fun z => f (G x y z))) ≤
      ∑ d, graphEdgeInfluence p (edge d) f := by
  let q : ℝ := 1-p
  have hd d x y z : delta d (fun y => f (G x y z)) y = edgeDifference f (edge d) (G x y z) := by
    simp [delta,edgeDifference,change]
  calc
    _ ≤ q * mean (p:ℝ) (fun x => mean (p:ℝ) (fun z =>
        ∑ d, edgeInfluence (p:ℝ) d (fun y => f (G x y z)))) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr p.2.2)
      exact expect_le p.2.1 p.2.2 fun x => row_energy_of_average hp h1 _
    _ = ∑ d : J, (p:ℝ)*q*(q * mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ)
        (fun z => (edgeDifference f (edge d) (G x y z))^2)))) := by
      simp only [q,edgeInfluence,hd,expect_finsum,expect_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [show (fun x => mean (p:ℝ) (fun z => mean (p:ℝ) (fun y =>
        (edgeDifference f (edge d) (G x y z))^2))) = fun x => mean (p:ℝ) (fun y => mean (p:ℝ) (fun z =>
        (edgeDifference f (edge d) (G x y z))^2)) from funext (fun x => expect_swap _ _)]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      let v (H : Graph n) := (edgeDifference f (edge d) H)^2
      have h := contract v (fun H => sq_nonneg (edgeDifference f (edge d) H))
      change (p:ℝ)*q*(q * mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ)
        (fun z => v (G x y z)))) ) ≤ (p:ℝ)*q*∫ H, v H ∂SimpleGraph.binomialRandom (Fin n) p
      exact mul_le_mul_of_nonneg_left h (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))

/-- Cost for the score at the first endpoint, charging only the second endpoint's row. -/
theorem charge_second_row {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (e : Edge n) (i j : Fin n) (f : Graph n → ℝ) :
    (1-(p:ℝ)) * rowInfluence (p:ℝ) (scoreOnRows (p:ℝ) e i j f) ≤
      ∑ d : SecondRow e i j, graphEdgeInfluence p d.1.1.1 f :=
  charge_row p hp h1 (endpointGraph e i j) _ (changeEdge_second e i j)
    (restricted_graph_average_le p e i j) f

/-- Cost for the score at the second endpoint, charging only the first endpoint's row. -/
theorem charge_first_row {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (e : Edge n) (i j : Fin n) (f : Graph n → ℝ) :
    (1-(p:ℝ)) * rowInfluence (p:ℝ) (fun y x => scoreOnRows (p:ℝ) e i j f x y) ≤
      ∑ d : FirstRow e i, graphEdgeInfluence p d.1.1 f := by
  apply charge_row p hp h1 (fun y x z => endpointGraph e i j x y z) _
    (fun y x z d b => changeEdge_first e i j x y z d b) _ f
  intro v hv
  calc
    _ = (1-(p:ℝ)) * mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ)
        (fun z => v (endpointGraph e i j x y z)))) := by
      congr 1
      exact expect_swap (p:ℝ) _
    _ ≤ _ := restricted_graph_average_le p e i j v hv

end CliqueSearch
