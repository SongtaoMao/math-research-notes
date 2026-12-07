import CliqueSearch.GraphPosterior

/-! # The posterior event on a fixed missing edge -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch
open BiasedCube

theorem mean_constant {E : Type*} [Fintype E] [DecidableEq E] (p c : ℝ) :
    mean p (fun _ : E → Bool => c) = c := by
  simpa [mean_one] using expect_mul (E:=E) p c (fun _ => 1)

private theorem mean_without_bit {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ)
    (e : E) (f : (E → Bool) → ℝ) (h : ∀ x, f (paste e x true) = f (paste e x false)) :
    mean p f = mean p (fun x => f (paste e x false)) := by
  have hrest (x : {i // i ≠ e} → Bool) : otherMass p e x = atom p x := by
    unfold otherMass atom
    rw [Finset.prod_subtype (Finset.univ.erase e) (p := fun i => i ≠ e) (by simp)]
    apply Finset.prod_congr rfl
    intro k _
    simp [paste,k.property]
  rw [mean_split p e]
  unfold mean
  apply Finset.sum_congr rfl
  intro x _
  rw [hrest,Fintype.sum_bool,h]
  simp only [weight,Bool.false_eq_true,↓reduceIte]
  ring

abbrev rowBits {n : ℕ} (e : Edge n) (i j : Fin n) (x : FirstRow e i → Bool)
    (y : SecondRow e i j → Bool) (z : Exterior e i j → Bool) : Edge n → Bool :=
  paste e (joinBits (fun d : Rest e => i ∈ d.1.1) x
    (joinBits (fun d : Away e i => j ∈ d.1.1.1) y z)) false

private theorem split_without_bit {n : ℕ} (p : ℝ) (e : Edge n) (i j : Fin n)
    (f : (Edge n → Bool) → ℝ) (h : ∀ x, f (paste e x true) = f (paste e x false)) :
    mean p f = mean p (fun x => mean p (fun y => mean p (fun z => f (rowBits e i j x y z)))) := by
  rw [mean_without_bit p e f h,mean_partition (P := fun d : Rest e => i ∈ d.1.1)]
  apply congrArg (mean p)
  funext x
  exact mean_partition p (fun d : Away e i => j ∈ d.1.1.1) _

private theorem retain_paste {n : ℕ} (e : Edge n) (i : Fin n) (hi : i ∈ e.1)
    (x : Edge n → Bool) (v : Rest e → Bool) :
    retain (incidentEdges i) x (paste e v true) = retain (incidentEdges i) x (paste e v false) := by
  funext k
  by_cases hk : k = e
  · subst k
    simp [retain,incidentEdges,hi]
  · simp [retain,paste,hk]

private theorem retain_row_first {n : ℕ} (e : Edge n) (i j : Fin n) (x y z x' y' z') :
    retain (incidentEdges i) (rowBits e i j x y z) (rowBits e i j x' y' z') =
      rowBits e i j x y' z' := by
  funext k
  by_cases hk : k = e
  · subst k
    simp [retain,rowBits,paste]
  · by_cases hi : i ∈ k.1 <;>
      simp [retain,incidentEdges,rowBits,paste,joinBits,Equiv.piEquivPiSubtypeProd,hk,hi]

private theorem retain_row_second {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x y z x' y' z') :
    let e := edgeBetween i j hij
    retain (incidentEdges j) (rowBits e i j x y z) (rowBits e i j x' y' z') =
      rowBits e i j x' y z' := by
  intro e
  funext k
  by_cases hk : k = e
  · subst k
    simp [retain,rowBits,paste]
  · have not_both (hi : i ∈ k.1) (hj : j ∈ k.1) : False :=
      hk (Subtype.ext (Sym2.eq_of_ne_mem hij hi hj (Sym2.mem_mk_left i j) (Sym2.mem_mk_right i j)))
    by_cases hi : i ∈ k.1 <;> by_cases hj : j ∈ k.1 <;>
      simp_all [retain,incidentEdges,rowBits,paste,joinBits,Equiv.piEquivPiSubtypeProd]

theorem revealed_first_row {n : ℕ} (p : ℝ) (i j : Fin n) (hij : i ≠ j)
    (f : Graph n → ℝ) (x y z) :
    let e := edgeBetween i j hij
    revealed p (incidentEdges i) (fun v => f (graphOfBits v)) (rowBits e i j x y z) =
      mean p (scoreOnRows p e i j f x) := by
  intro e
  unfold revealed
  rw [split_without_bit p e i j _ (fun v => congrArg (fun b => f (graphOfBits b))
    (retain_paste e i (Sym2.mem_mk_left i j) _ v))]
  simp_rw [retain_row_first]
  rw [mean_constant]
  rfl

theorem revealed_second_row {n : ℕ} (p : ℝ) (i j : Fin n) (hij : i ≠ j)
    (f : Graph n → ℝ) (x y z) :
    let e := edgeBetween i j hij
    revealed p (incidentEdges j) (fun v => f (graphOfBits v)) (rowBits e i j x y z) =
      mean p (fun x => scoreOnRows p e i j f x y) := by
  intro e
  unfold revealed
  rw [split_without_bit p e i j _ (fun v => congrArg (fun b => f (graphOfBits b))
    (retain_paste e j (Sym2.mem_mk_right i j) _ v))]
  have hs (x' y' z') : retain (incidentEdges j) (rowBits e i j x y z) (rowBits e i j x' y' z') =
      rowBits e i j x' y z' := retain_row_second i j hij x y z x' y' z'
  simp_rw [hs,mean_constant]
  rfl

end CliqueSearch
