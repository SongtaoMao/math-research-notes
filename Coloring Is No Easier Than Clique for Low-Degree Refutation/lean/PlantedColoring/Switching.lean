import PlantedColoring.Fourier

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Switching a fixed graph by independent vertex signs. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.Switching
open PlantedColoring.Fourier

variable {V : Type*}

/-- Switch adjacency exactly when the two vertex labels differ. -/
def switched (G : SimpleGraph V) (σ : V → Bool) : SimpleGraph V where
  Adj u v := if σ u = σ v then G.Adj u v else ¬ G.Adj u v
  symm := ⟨by
    intro u v
    by_cases h : σ u = σ v
    · rw [if_pos h, if_pos h.symm]; exact SimpleGraph.Adj.symm
    · rw [if_neg h, if_neg (Ne.symm h)]; exact mt SimpleGraph.Adj.symm⟩
  loopless := ⟨fun v => by simp⟩

/-- Vertices with the same original color and the same sign remain nonadjacent. -/
def refine {G : SimpleGraph V} {C : Type*} (c : G.Coloring C) (σ : V → Bool) :
    (switched G σ).Coloring (C × Bool) :=
  SimpleGraph.Coloring.mk (fun v => (c v, σ v)) (by
    intro u v hadj heq
    have hs : σ u = σ v := congrArg Prod.snd heq
    exact c.valid (by simpa [switched, hs] using hadj) (congrArg Prod.fst heq))

theorem switched_colorable {G : SimpleGraph V} {q : ℕ} (h : G.Colorable q) (σ : V → Bool) :
    (switched G σ).Colorable (2 * q) := by
  obtain ⟨c⟩ := h
  simpa [Fintype.card_prod, Nat.mul_comm] using (refine c σ).colorable

variable [Fintype V] [DecidableEq V]

/-- Number of edge ends at a vertex. An ordered pair merely names the two ends. -/
def degree : List (V × V) → V → ℕ
  | [], _ => 0
  | p :: es, v => (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0) + degree es v

def factor (σ : V → Bool) (es : List (V × V)) : ℝ :=
  (es.map fun p => sign (σ p.1) * sign (σ p.2)).prod

private theorem oneEnd (σ : V → Bool) (u : V) :
    (∏ v, sign (σ v) ^ (if v = u then 1 else 0 : ℕ)) = sign (σ u) := by
  have h (v : V) : sign (σ v) ^ (if v = u then 1 else 0 : ℕ) =
      (if v = u then sign (σ v) else 1) := by split <;> simp_all
  simp_rw [h]
  simp

/-- Collect the two factors contributed by each edge at their incident vertices. -/
theorem factor_by_vertex (es : List (V × V)) (σ : V → Bool) :
    factor σ es = ∏ v, sign (σ v) ^ degree es v := by
  induction es with
  | nil => simp [factor, degree]
  | cons p es ih =>
    simp only [degree, pow_add, Finset.prod_mul_distrib, oneEnd]
    simpa [factor] using congrArg (fun x => sign (σ p.1) * sign (σ p.2) * x) ih

private theorem singleAverage (d : ℕ) :
    (∑ b : Bool, sign b ^ d) = if Even d then (2 : ℝ) else 0 := by
  by_cases h : Even d
  · norm_num [Fintype.univ_bool, sign, h, h.neg_one_pow]
  · have ho : Odd d := Nat.not_even_iff_odd.mp h
    simp [Fintype.univ_bool, sign, h, ho.neg_one_pow]

/-- Averaging the switched edge product keeps precisely the even-degree terms. -/
theorem switched_moment (es : List (V × V)) (rawProduct : ℝ) :
    uniform (fun σ : V → Bool => rawProduct * factor σ es) =
      if ∀ v, Even (degree es v) then rawProduct else 0 := by
  classical
  rw [uniform_mul]
  unfold uniform
  simp_rw [factor_by_vertex]
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun v b => sign b ^ degree es v)]
  simp_rw [singleAverage]
  by_cases h : ∀ v, Even (degree es v)
  · simp [h]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)]
    simp [h]

end PlantedColoring.Switching
