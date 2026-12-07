import CliqueSearch.Greedy
import CliqueSearch.RandomCubic

/-! Bounds on the influence of the indicator of the actual greedy output. -/
noncomputable section
namespace CliqueSearch
open MeasureTheory BiasedCube
open scoped BigOperators Sym2

def greedyPoint {n : ℕ} (s : ℕ) (G : Graph n) := cliqueVector (greedyClique G s)

private theorem cliqueVector_sq_change {n : ℕ} (S T : Finset (Fin n)) :
    ‖cliqueVector S - cliqueVector T‖^2 ≤ (S.card:ℝ) + T.card := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ i, ((if i ∈ S then (1:ℝ) else 0) + (if i ∈ T then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      change ((if i ∈ S then (1:ℝ) else 0) - (if i ∈ T then 1 else 0))^2 ≤ _
      split_ifs <;> norm_num
    _ = _ := by simp [Finset.sum_add_distrib]

theorem greedy_influence_upper {n : ℕ} (p : unitInterval) (s : ℕ) :
    vectorInfluence (p:ℝ) (@greedyPoint n s) ≤ (1-(p:ℝ))*(2*s)*((s.choose 2:ℕ):ℝ) := by
  classical
  let c := fun (x : Edge n → Bool) (e : Edge n) =>
    ‖greedyPoint s (graphOfBits x) - greedyPoint s (graphOfBits (Function.update x e false))‖^2
  have repr : vectorInfluence (p:ℝ) (@greedyPoint n s) = (1-(p:ℝ))*mean p (fun x =>
      ∑ e, if x e then c x e else 0) := by
    unfold vectorInfluence
    rw [expect_finsum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← present_average]
    simp only [c,Function.update_idem]
    ring
  have point (x : Edge n → Bool) (e : Edge n) :
      (if x e then c x e else 0) ≤
        if e.1 ∈ cliquePairs (greedyClique (graphOfBits x) s) then 2*(s:ℝ) else 0 := by
    by_cases hbit : x e = true
    · simp only [hbit, ↓reduceIte]
      by_cases he : e.1 ∈ cliquePairs (greedyClique (graphOfBits x) s)
      · rw [if_pos he]
        have h := cliqueVector_sq_change (greedyClique (graphOfBits x) s)
          (greedyClique (graphOfBits (Function.update x e false)) s)
        exact h.trans (by
          have h1 : ((greedyClique (graphOfBits x) s).card : ℝ) ≤ s := by exact_mod_cast greedyClique_card_le _ _
          have h2 : ((greedyClique (graphOfBits (Function.update x e false)) s).card : ℝ) ≤ s := by
            exact_mod_cast greedyClique_card_le _ _
          linarith)
      · rw [if_neg he]
        obtain ⟨e,hne⟩ := e
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa using hne
          have hg : (graphOfBits x).Adj a b := (mem_graphOfBits _ _).mpr hbit
          have same := not_iff_not.mpr (deleteEdge_changes_greedyClique (graphOfBits x) s hg)
          have miss : ¬(a ∈ greedyClique (graphOfBits x) s ∧ b ∈ greedyClique (graphOfBits x) s) := by
            simpa [mk_mem_cliquePairs,hab] using he
          have eq := not_not.mp (same.mpr miss)
          simp [c,greedyPoint,graphOfBits_delete,eq]
    · simp [hbit]; split <;> positivity
  have cap (x : Edge n → Bool) : ∑ e, (if x e then c x e else 0) ≤
      2*(s:ℝ) * ((s.choose 2:ℕ):ℝ) := by
    let S := greedyClique (graphOfBits x) s
    apply (Finset.sum_le_sum (fun e _ => point x e)).trans
    calc
      _ ≤ ∑ e : Sym2 (Fin n), if e ∈ cliquePairs S then 2*(s:ℝ) else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun e : Sym2 (Fin n) => ¬e.IsDiag)
          (fun e => by simp) (fun e => if e ∈ cliquePairs S then 2*(s:ℝ) else 0)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => by split <;> positivity)
      _ = 2*(s:ℝ)*((S.card.choose 2:ℕ):ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose 2 (greedyClique_card_le _ _))
        (by positivity)
  rw [repr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr p.2.2)
  simpa only [mean_constant] using expect_le p.2.1 p.2.2 cap

theorem greedy_count_eq_mass {n : ℕ} (p : unitInterval) (s : ℕ) :
    (∫ G, ((greedyClique G s).card : ℝ) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∑ i, scoreMass (p:ℝ) (3/4) (@greedyPoint n s) i := by
  rw [← integral_above_eq_mass]
  congr 1
  funext G
  have h : above (3/4) (greedyPoint s G) = greedyClique G s := by
    ext i
    by_cases hi : i ∈ greedyClique G s <;> norm_num [above,greedyPoint,cliqueVector,hi]
  rw [h]

end CliqueSearch
