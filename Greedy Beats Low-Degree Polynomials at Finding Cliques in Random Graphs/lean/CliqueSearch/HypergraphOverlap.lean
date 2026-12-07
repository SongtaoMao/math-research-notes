import CliqueSearch.HypergraphCapacity
import CliqueSearch.Overlap

/-! Overlap estimates for retained independent sets in an ordinary uniform
hypergraph. The number of already exposed hyperedges depends only on the
size of the intersection. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Classical
open scoped BigOperators

abbrev UniformGraph (r n : ℕ) := UniformEdge (Fin n) r → Bool

@[simp] theorem mem_inducedEdges {V : Type*} {r : ℕ} {S : Finset V} {e : UniformEdge V r} :
    e ∈ inducedEdges S r ↔ e.val ⊆ S := by
  simp [inducedEdges,Finset.mem_powersetCard,e.2]

theorem inducedEdges_inter {V : Type*} [DecidableEq V] (r : ℕ) (A S : Finset V) :
    inducedEdges A r ∩ inducedEdges S r = inducedEdges (A ∩ S) r := by
  ext e
  simp [Finset.subset_inter_iff]

theorem forced_union_lower {V : Type*} [DecidableEq V] (r : ℕ) (A S : Finset V)
    (F : Finset (UniformEdge V r)) (hF : F ⊆ inducedEdges A r) :
    F.card + (S.card.choose r - (S ∩ A).card.choose r) ≤ (F ∪ inducedEdges S r).card := by
  have sub : F ∩ inducedEdges S r ⊆ inducedEdges S r ∩ inducedEdges A r :=
    fun e he => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).2,hF (Finset.mem_inter.mp he).1⟩
  have hc := Finset.card_le_card sub
  rw [inducedEdges_inter,card_inducedEdges] at hc
  have hu := Finset.card_union_add_card_inter F (inducedEdges S r)
  rw [card_inducedEdges] at hu
  have := Finset.card_le_card (Finset.subset_union_left (s₂ := inducedEdges S r) (s₁ := F))
  omega

theorem choose_ratio_mono {r t s : ℕ} (hr : 0 < r) (ht : t ≤ s) :
    t.choose r*s ≤ s.choose r*t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  cases t with
  | zero => simp
  | succ t =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
    calc
      _ = (s+1)*(t+1)*t.choose r := by rw [mul_right_comm,←Nat.add_one_mul_choose_eq];simp only [Nat.succ_eq_add_one];ring
      _ ≤ (s+1)*(t+1)*s.choose r := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
      _ = _ := by rw [mul_right_comm ((s+1).choose (r+1)),←Nat.add_one_mul_choose_eq];ring

theorem uniform_overlap_penalty {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : t ≤ s)
    (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hbud : 1 ≤ p^(s.choose r)*q^s) :
    p^(s.choose r-t.choose r) ≤ p^(s.choose r)*q^t := by
  have hpos : 1 ≤ p^(t.choose r)*q^t := by
    apply (one_le_pow_iff_of_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)) hs.ne').mp
    calc
      1 ≤ (p^(s.choose r)*q^s)^t := one_le_pow₀ hbud
      _ ≤ (p^(t.choose r)*q^t)^s := by
        simp only [mul_pow,← pow_mul]
        rw [mul_comm t s]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hp hp' (choose_ratio_mono hr ht)) (pow_nonneg hq _)
  calc
    _ = p^(s.choose r-t.choose r)*1 := by simp
    _ ≤ p^(s.choose r-t.choose r)*(p^(t.choose r)*q^t) :=
      mul_le_mul_of_nonneg_left hpos (pow_nonneg hp _)
    _ = _ := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (Nat.choose_le_choose r ht)]
end CliqueSearch.Hypergraph
