import CliqueSearch.RowLaw

/-! # Conditional row probabilities and the count of affected neighbours -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch
open BiasedCube

def posteriorSet {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i : Fin n) :
    Finset (Edge n → Bool) := Finset.univ.filter (fun x => posteriorEvent p a f i x)

def absentProbability {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i : Fin n) (e : Edge n) : ℝ :=
  absentMass p (posteriorSet p a f i) e / (1-p)

def badNeighbour {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i j : Fin n) : Prop :=
  ∃ hij : i ≠ j, absentProbability p a f i (edgeBetween i j hij) < posteriorMass p a f i/2

theorem posteriorSet_mass {n : ℕ} (p a : ℝ) (f : Graph n → Point n) (i : Fin n) :
    eventMass p (posteriorSet p a f i) = posteriorMass p a f i := by
  unfold eventMass posteriorSet posteriorMass mean
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases h : posteriorEvent p a f i x <;> simp [event,bit,h]

theorem absentProbability_le {n : ℕ} (p : unitInterval) (a : ℝ) (f : Graph n → Point n)
    (i : Fin n) (e : Edge n) : absentProbability p a f i e ≤ posteriorMass p a f i / (1-(p:ℝ)) := by
  unfold absentProbability
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr p.2.2)
  rw [← posteriorSet_mass]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro x _ _
  exact Finset.prod_nonneg fun d _ => by cases x d <;> simp [weight,p.2.1,p.2.2]

private theorem absent_as_integral {n : ℕ} (p : unitInterval) (a : ℝ) (f : Graph n → Point n)
    (i : Fin n) (e : Edge n) :
    absentMass p (posteriorSet p a f i) e =
      ∫ G, (if graphBits G e then 0 else event (posteriorEvent p a f i) (graphBits G))
        ∂SimpleGraph.binomialRandom (Fin n) p := by
  have hx (x : Edge n → Bool) : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv x
  rw [integral_eq_cube_mean]
  unfold absentMass eventMass posteriorSet mean
  simp only [Finset.filter_filter,Finset.sum_filter,hx]
  apply Finset.sum_congr rfl
  intro x _
  cases hb : x e <;> cases ha : posteriorEvent p a f i x <;> simp [event,bit,ha]

theorem first_row_probability {n : ℕ} (p : unitInterval) (h1 : (p:ℝ) < 1)
    (a : ℝ) (f : Graph n → Point n) (i j : Fin n) (hij : i ≠ j) :
    let e := edgeBetween i j hij
    absentProbability p a f i e =
      mean (p:ℝ) (event (rowThreshold p a (scoreOnRows p e i j (fun G => f G i)))) := by
  intro e
  have hb (x y z) : graphBits (endpointGraph e i j x y z) = rowBits e i j x y z :=
    (graphCubeEquiv n).right_inv _
  have hrow (x y z) : posteriorEvent p a f i (rowBits e i j x y z) =
      rowThreshold p a (scoreOnRows p e i j (fun G => f G i)) x := by
    unfold posteriorEvent rowThreshold
    exact congrArg (fun h : ℝ => decide (a ≤ h))
      (revealed_first_row (p:ℝ) i j hij (fun G => f G i) x y z)
  unfold absentProbability
  rw [absent_as_integral,integral_on_absent_edge p e i j]
  simp only [hb,event,hrow,mean_constant]
  exact mul_div_cancel_left₀ _ (sub_pos.mpr h1).ne'

theorem second_row_probability {n : ℕ} (p : unitInterval) (h1 : (p:ℝ) < 1)
    (a : ℝ) (f : Graph n → Point n) (i j : Fin n) (hij : i ≠ j) :
    let e := edgeBetween i j hij
    absentProbability p a f j e =
      mean (p:ℝ) (event (rowThreshold p a (fun y x => scoreOnRows p e i j (fun G => f G j) x y))) := by
  intro e
  have hb (x y z) : graphBits (endpointGraph e i j x y z) = rowBits e i j x y z :=
    (graphCubeEquiv n).right_inv _
  have hrow (x y z) : posteriorEvent p a f j (rowBits e i j x y z) =
      rowThreshold p a (fun y x => scoreOnRows p e i j (fun G => f G j) x y) y := by
    unfold posteriorEvent rowThreshold
    exact congrArg (fun h : ℝ => decide (a ≤ h))
      (revealed_second_row (p:ℝ) i j hij (fun G => f G j) x y z)
  unfold absentProbability
  rw [absent_as_integral,integral_on_absent_edge p e i j]
  simp only [hb,event,hrow,mean_constant]
  exact mul_div_cancel_left₀ _ (sub_pos.mpr h1).ne'

theorem bad_neighbour_count {n : ℕ} (p : unitInterval) (h1 : (p:ℝ)<1)
    (a : ℝ) (f : Graph n → Point n) (i : Fin n) (hu : 0 < posteriorMass p a f i)
    (S : Finset (Fin n)) [DecidablePred (badNeighbour p a f i)] :
    ((S.filter (badNeighbour p a f i)).card : ℝ) ≤
      2/(1-(p:ℝ))^2 * Real.log (1/posteriorMass p a f i) := by
  classical
  let T := Finset.univ.filter (fun e : Edge n => absentProbability p a f i e < posteriorMass p a f i/2)
  have ht : (T.card : ℝ) ≤ 2/(1-(p:ℝ))^2 * Real.log (1/posteriorMass p a f i) := by
    rw [← posteriorSet_mass]
    apply biased_coordinate_count p.2.1 h1 _ (by rwa [posteriorSet_mass]) T
    intro e he
    have h := (div_lt_iff₀ (sub_pos.mpr h1)).mp (Finset.mem_filter.mp he).2
    rw [posteriorSet_mass]
    linarith
  apply le_trans _ ht
  exact_mod_cast Finset.card_le_card_of_injective (s := S.filter (badNeighbour p a f i)) (t := T)
    (f := fun j => ⟨edgeBetween i j (Finset.mem_filter.mp j.2).2.choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp j.2).2.choose_spec⟩⟩) (by
      intro j k he
      apply Subtype.ext
      apply (Sym2.mkEmbedding i).injective
      exact congrArg (fun t : T => t.1.1) he)

end CliqueSearch
