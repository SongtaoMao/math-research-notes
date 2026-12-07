import CliqueSearch.GraphPosterior

/-! # Summing the appearances of an off-vertex edge in endpoint rows -/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace CliqueSearch
open BiasedCube

def directedCharge {n : ℕ} (p : unitInterval) (f : Graph n → Point n) (i j : Fin n) : ℝ :=
  ∑ e ∈ (Finset.univ \ incidentEdges i).filter (fun e => j ∈ e.1), graphEdgeInfluence p e (fun G => f G i)

theorem graphEdgeInfluence_nonneg {n : ℕ} (p : unitInterval) (d : Edge n) (f : Graph n → ℝ) :
    0 ≤ graphEdgeInfluence p d f :=
  mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (integral_nonneg fun _ => sq_nonneg _)

theorem graphEdgeInfluence_eq {n : ℕ} (p : unitInterval) (d : Edge n) (f : Graph n → ℝ) :
    graphEdgeInfluence p d f = edgeInfluence (p:ℝ) d (fun x => f (graphOfBits x)) := by
  have hx (x : Edge n → Bool) : graphBits (graphOfBits x) = x := (graphCubeEquiv n).right_inv _
  simp [graphEdgeInfluence,edgeInfluence,integral_eq_cube_mean,edgeDifference,changeEdge,delta,hx]

theorem directedCharge_nonneg {n : ℕ} (p : unitInterval) (f : Graph n → Point n) (i j : Fin n) :
    0 ≤ directedCharge p f i j := Finset.sum_nonneg fun e _ => graphEdgeInfluence_nonneg p e _

theorem offCharge_nonneg {n : ℕ} (p : unitInterval) (f : Graph n → Point n) (i : Fin n) :
    0 ≤ offCharge p f i := by
  unfold offCharge
  apply Finset.sum_nonneg
  intro d _
  rw [← graphEdgeInfluence_eq p d (fun G => f G i)]
  apply graphEdgeInfluence_nonneg

theorem directedCharge_sum {n : ℕ} (p : unitInterval) (f : Graph n → Point n)
    (i : Fin n) (S : Finset (Fin n)) :
    ∑ j ∈ S, directedCharge p f i j ≤ 2*offCharge p f i := by
  calc
    _ ≤ ∑ j : Fin n, directedCharge p f i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun j _ _ => directedCharge_nonneg p f i j)
    _ = _ := by
      simp only [directedCharge,Finset.sum_filter]
      rw [Finset.sum_comm]
      unfold offCharge
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun j : Fin n => j ∈ d.1) = d.1.toFinset := by
        ext j; simp [Sym2.mem_toFinset]
      rw [he,Finset.sum_const,Sym2.card_toFinset_of_not_isDiag _ d.2,graphEdgeInfluence_eq]
      simp

private theorem sum_row_le {n : ℕ} {T : Type*} [Fintype T] (p : unitInterval) (f : Graph n → Point n)
    (i j : Fin n) (edge : T ↪ Edge n) (hi : ∀ k, i ∉ (edge k).1) (hj : ∀ k, j ∈ (edge k).1) :
    ∑ k, graphEdgeInfluence p (edge k) (fun G => f G i) ≤ directedCharge p f i j := by
  calc
    _ = ∑ d ∈ Finset.univ.map edge, graphEdgeInfluence p d (fun G => f G i) := (Finset.sum_map _ _ _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => graphEdgeInfluence_nonneg p d _)
      intro d hd
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hd
      simp [incidentEdges,hi k,hj k]

theorem charge_second_directed {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (i j : Fin n) (hij : i ≠ j) (f : Graph n → Point n) :
    let e := edgeBetween i j hij
    (1-(p:ℝ)) * rowInfluence (p:ℝ) (scoreOnRows (p:ℝ) e i j (fun G => f G i)) ≤ directedCharge p f i j := by
  intro e
  apply (charge_second_row p hp h1 e i j _).trans
  let edge : SecondRow e i j ↪ Edge n := ⟨fun k => k.1.1.1, fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))⟩
  exact sum_row_le p f i j edge (fun k => k.1.2) (fun k => k.2)

theorem charge_first_directed {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (h1 : (p:ℝ)<1)
    (i j : Fin n) (hij : i ≠ j) (f : Graph n → Point n) :
    let e := edgeBetween i j hij
    (1-(p:ℝ)) * rowInfluence (p:ℝ) (fun y x => scoreOnRows (p:ℝ) e i j (fun G => f G j) x y)
      ≤ directedCharge p f j i := by
  intro e
  apply (charge_first_row p hp h1 e i j _).trans
  let edge : FirstRow e i ↪ Edge n := ⟨fun k => k.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  apply sum_row_le p f j i edge _ (fun k => k.2)
  intro k hj
  exact k.1.2 (Subtype.ext (Sym2.eq_of_ne_mem hij k.2 hj (Sym2.mem_mk_left i j) (Sym2.mem_mk_right i j)))

end CliqueSearch
