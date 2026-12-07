import CliqueSearch.PosteriorPair
import CliqueSearch.GraphCube
import CliqueSearch.CliqueHull

/-! # Conditioning on a missing edge in the graph model -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch.BiasedCube

variable {E : Type*} [Fintype E] [DecidableEq E]

def joinBits (P : E → Prop) [DecidablePred P] (x : Subtype P → Bool)
    (y : {e // ¬ P e} → Bool) : E → Bool :=
  (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (x,y)

theorem mean_partition (p : ℝ) (P : E → Prop) [DecidablePred P] (f : (E → Bool) → ℝ) :
    mean p f = mean p (fun x => mean p (fun y => f (joinBits P x y))) := by
  have hatom (x : Subtype P → Bool) (y : {e // ¬P e} → Bool) :
      atom p (joinBits P x y) = atom p x * atom p y := by
    unfold atom
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro k hk <;>
      simp [joinBits,Equiv.piEquivPiSubtypeProd,k.property]
  unfold mean
  rw [← (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change atom p (joinBits P x y) * _ = _
  rw [hatom,mul_assoc]
  rfl

theorem mean_on_absent (p : ℝ) (e : E) (f : (E → Bool) → ℝ) :
    mean p (fun x => if x e then 0 else f x) =
      (1-p) * mean p (fun y => f (paste e y false)) := by
  have hrest (x : {i // i ≠ e} → Bool) : otherMass p e x = atom p x := by
    unfold otherMass atom
    rw [Finset.prod_subtype (Finset.univ.erase e) (p := fun i => i ≠ e) (by simp)]
    apply Finset.prod_congr rfl
    intro k _
    simp [paste,k.property]
  have heq (x : {i // i ≠ e} → Bool) (b : Bool) : paste e x b e = b := by simp [paste]
  rw [mean_split p e]
  simp only [Fintype.sum_bool,heq,Bool.false_eq_true,↓reduceIte,weight,mul_zero,zero_add,
    hrest,mean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end CliqueSearch.BiasedCube
namespace CliqueSearch
open BiasedCube

def edgeBetween {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Edge n :=
  ⟨s(i,j),Sym2.mk_isDiag_iff.not.mpr hij⟩

abbrev Rest {n : ℕ} (e : Edge n) := {d : Edge n // d ≠ e}
abbrev FirstRow {n : ℕ} (e : Edge n) (i : Fin n) := {d : Rest e // i ∈ d.1.1}
abbrev Away {n : ℕ} (e : Edge n) (i : Fin n) := {d : Rest e // i ∉ d.1.1}
abbrev SecondRow {n : ℕ} (e : Edge n) (i j : Fin n) := {d : Away e i // j ∈ d.1.1.1}
abbrev Exterior {n : ℕ} (e : Edge n) (i j : Fin n) := {d : Away e i // j ∉ d.1.1.1}

def endpointGraph {n : ℕ} (e : Edge n) (i j : Fin n) (x : FirstRow e i → Bool)
    (y : SecondRow e i j → Bool) (z : Exterior e i j → Bool) : Graph n :=
  graphOfBits (paste e (joinBits (fun d : Rest e => i ∈ d.1.1) x
    (joinBits (fun d : Away e i => j ∈ d.1.1.1) y z)) false)

theorem endpointGraph_nonedge {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (x y z) : ¬ (endpointGraph (edgeBetween i j hij) i j x y z).Adj i j := by
  change ¬ (edgeBetween i j hij).1 ∈ (graphOfBits _).edgeSet
  rw [mem_graphOfBits]
  simp [paste]

set_option maxHeartbeats 600000 in
/-- Graph expectation restricted to an absent edge. Dividing by 1-p gives
the independent product of the two endpoint rows and all exterior edges. -/
theorem integral_on_absent_edge {n : ℕ} (p : unitInterval) (e : Edge n) (i j : Fin n)
    (f : Graph n → ℝ) :
    (∫ G, (if graphBits G e then 0 else f G) ∂SimpleGraph.binomialRandom (Fin n) p) =
      (1-(p:ℝ)) * mean (p:ℝ) (fun x => mean (p:ℝ) (fun y => mean (p:ℝ)
        (fun z => f (endpointGraph e i j x y z)))) := by
  have hx (x : Edge n → Bool) : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv x
  rw [integral_eq_cube_mean]
  simp only [hx]
  rw [mean_on_absent, mean_partition (P := fun d : Rest e => i ∈ d.1.1)]
  congr 1
  congr 1
  funext x
  exact mean_partition (p:ℝ) (fun d : Away e i => j ∈ d.1.1.1) _

def scoreOnRows {n : ℕ} (p : ℝ) (e : Edge n) (i j : Fin n) (f : Graph n → ℝ)
    (x : FirstRow e i → Bool) (y : SecondRow e i j → Bool) : ℝ :=
  mean p (fun z => f (endpointGraph e i j x y z))

/-- Given a fixed endpoint row, the score still averages over the other row. -/
def rowThreshold {I J : Type*} [Fintype J] [DecidableEq J] (p a : ℝ)
    (g : (I → Bool) → (J → Bool) → ℝ) (x : I → Bool) : Bool :=
  decide (a ≤ mean p (g x))

private theorem averaged_nonedge {E : Type*} [Fintype E] [DecidableEq E] (p : unitInterval)
    (f g : (E → Bool) → ℝ) (h : ∀ z, f z + g z ≤ 1) :
    mean (p:ℝ) f + mean p g ≤ 1 := by
  rw [← mean_one (E:=E) (p:ℝ)]
  unfold mean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left (h x)
  exact Finset.prod_nonneg fun i _ => by cases x i <;> simp [weight,p.2.1,p.2.2]

set_option maxHeartbeats 600000 in
/-- The pair inequality for feasible scores of the actual graph, with the
two conditioned event probabilities defined by averaging over their rows. -/
theorem graph_posterior_pair {n m : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (h1 : (p:ℝ) < 1) {a L : ℝ} (ha : 1/2 < a) (hL : 0 < L)
    (i j : Fin n) (hij : i ≠ j) (f : Graph n → Point n)
    (hf : ∀ G, f G ∈ cappedHull G m) :
    let e := edgeBetween i j hij
    let g := scoreOnRows (p:ℝ) e i j (fun G => f G i)
    let h := fun y x => scoreOnRows (p:ℝ) e i j (fun G => f G j) x y
    let u := mean (p:ℝ) (event (rowThreshold p a g))
    let v := mean (p:ℝ) (event (rowThreshold p a h))
    0 < u → 0 < v → L ≤ 1 + Real.log (1/u) → L ≤ 1 + Real.log (1/v) →
      (2*a-1)^2 * u*v*L ≤ 2*rareConstant p * (rowInfluence p g + rowInfluence p h) := by
  intro e g h u v hu hv hLu hLv
  apply nonedge_pair_energy hp h1 ha hL _ _ g h _ _ _ hu hv hLu hLv
  · intro x hx
    exact of_decide_eq_true hx
  · intro y hy
    exact of_decide_eq_true hy
  · intro x y
    exact averaged_nonedge p _ _ (fun z => hull_nonedge (hf _) hij (endpointGraph_nonedge i j hij x y z))

end CliqueSearch
