import CliqueSearch.Model
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! The stopped greedy scan and the effect of deleting an edge from its input. -/
namespace CliqueSearch

noncomputable section
open Classical

/-- Scan the remaining list in order, starting from the accepted set `A`.
The list `List.ofFn id` gives the usual order on the vertex labels. -/
def greedyScan {n : ℕ} (G : Graph n) (s : ℕ) (A : Finset (Fin n)) :
    List (Fin n) → Finset (Fin n)
  | [] => A
  | v :: vs => if A.card < s ∧ G.IsClique (↑(insert v A) : Set (Fin n))
      then greedyScan G s (insert v A) vs else greedyScan G s A vs

theorem subset_greedyScan {n : ℕ} (G : Graph n) (s : ℕ)
    (A : Finset (Fin n)) (vs : List (Fin n)) : A ⊆ greedyScan G s A vs := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    rw [greedyScan]
    split
    · exact (Finset.subset_insert v A).trans (ih _)
    · exact ih _

theorem greedyScan_isClique {n : ℕ} (G : Graph n) (s : ℕ)
    {A : Finset (Fin n)} (hc : G.IsClique (A : Set (Fin n))) (vs : List (Fin n)) :
    G.IsClique (greedyScan G s A vs : Set (Fin n)) := by
  induction vs generalizing A with
  | nil => exact hc
  | cons v vs ih =>
    rw [greedyScan]
    split
    · rename_i h; exact ih h.2
    · exact ih hc

theorem greedyScan_card_le {n : ℕ} (G : Graph n) (s : ℕ)
    {A : Finset (Fin n)} (hs : A.card ≤ s) (vs : List (Fin n)) :
    (greedyScan G s A vs).card ≤ s := by
  induction vs generalizing A with
  | nil => exact hs
  | cons v vs ih =>
    rw [greedyScan]
    split
    · rename_i h
      exact ih ((Finset.card_insert_le v A).trans (by omega))
    · exact ih hs

/-- A subgraph gives exactly the same greedy output if all the edges of
the original output remain. Rejected vertices cannot become acceptable
after deleting edges while the accepted prefix is unchanged. -/
theorem greedyScan_subgraph {n : ℕ} {G H : Graph n} (hHG : H ≤ G) (s : ℕ)
    (A : Finset (Fin n)) (vs : List (Fin n))
    (h : H.IsClique (greedyScan G s A vs : Set (Fin n))) :
    greedyScan H s A vs = greedyScan G s A vs := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    by_cases hg : A.card < s ∧ G.IsClique (↑(insert v A) : Set (Fin n))
    · simp only [greedyScan, if_pos hg] at h ⊢
      have hi : H.IsClique (↑(insert v A) : Set (Fin n)) :=
        Set.Pairwise.mono (show (↑(insert v A) : Set (Fin n)) ⊆ greedyScan G s (insert v A) vs
          from subset_greedyScan G s (insert v A) vs) h
      rw [if_pos ⟨hg.1, hi⟩]
      exact ih _ h
    · have hh : ¬ (A.card < s ∧ H.IsClique (↑(insert v A) : Set (Fin n))) :=
        fun h => hg ⟨h.1, h.2.mono hHG⟩
      simp only [greedyScan, if_neg hg, if_neg hh] at h ⊢
      exact ih _ h

/-- The indicator of the output of the algorithm in the greedy corollary. -/
def greedyClique {n : ℕ} (G : Graph n) (s : ℕ) : Finset (Fin n) :=
  greedyScan G s ∅ (List.ofFn id)

theorem greedyClique_isClique {n : ℕ} (G : Graph n) (s : ℕ) :
    G.IsClique (greedyClique G s : Set (Fin n)) :=
  greedyScan_isClique G s (by simp) _

theorem greedyClique_card_le {n : ℕ} (G : Graph n) (s : ℕ) :
    (greedyClique G s).card ≤ s := greedyScan_card_le G s (by simp) _

/-- Deleting a present edge changes the greedy scan precisely when both
of its endpoints had been accepted. -/
theorem deleteEdge_changes_greedyClique {n : ℕ} (G : Graph n) (s : ℕ)
    {a b : Fin n} (hab : G.Adj a b) :
    greedyClique (G.deleteEdges ({Sym2.mk a b} : Set (Sym2 (Fin n)))) s ≠ greedyClique G s ↔
      a ∈ greedyClique G s ∧ b ∈ greedyClique G s := by
  classical
  let H := G.deleteEdges ({Sym2.mk a b} : Set (Sym2 (Fin n)))
  have leG : H ≤ G := fun _ _ h => SimpleGraph.deleteEdges_adj.mp h |>.1
  constructor
  · contrapose!
    intro missing
    apply greedyScan_subgraph leG
    intro x hx y hy hxy
    have hadj := greedyClique_isClique G s hx hy hxy
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hadj, ?_⟩
    intro he
    change Sym2.mk x y = Sym2.mk a b at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact missing hx hy
    · exact missing hy hx
  · rintro ⟨ha,hb⟩ hEq
    have hc := greedyClique_isClique H s
    change greedyClique H s = greedyClique G s at hEq
    rw [hEq] at hc
    exact (SimpleGraph.deleteEdges_adj.mp (hc ha hb hab.ne)).2 rfl

end
end CliqueSearch
