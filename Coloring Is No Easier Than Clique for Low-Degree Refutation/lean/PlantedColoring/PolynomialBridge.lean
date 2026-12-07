import PlantedColoring.Paper

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Edge-indicator polynomials and Fourier polynomials on the Boolean graph cube.
Powers of a single indicator collapse, and a squarefree edge monomial expands in
exactly the characters indexed by subsets of its support. -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace PlantedColoring.PolynomialBridge
open Fourier
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- In the graph cube a false bit is a present edge. -/
def indicator (x : Cube E) (e : E) : ℝ := if x e then 0 else 1

/-- Evaluate a real multivariate polynomial on the graph's actual edge indicators. -/
def evaluate (p : MvPolynomial E ℝ) (x : Cube E) : ℝ := MvPolynomial.eval (indicator x) p

theorem graph_indicator {V : Type*} [LinearOrder V] (x : Cube (GraphLaw.Edge V))
    (e : GraphLaw.Edge V) :
    indicator x e = if (GraphLaw.graph x).Adj e.val.1 e.val.2 then 1 else 0 := by
  rcases e with ⟨⟨u,v⟩,h⟩
  cases hb : x ⟨(u,v),h⟩ <;>
    simp [indicator,GraphLaw.graph,h,not_lt_of_ge h.le,hb]

omit [Fintype E] [DecidableEq E] in
private theorem indicator_pow (x : Cube E) {s : E →₀ ℕ} {e : E} (he : e ∈ s.support) :
    indicator x e ^ s e = indicator x e := by
  have hp : s e ≠ 0 := Finsupp.mem_support_iff.mp he
  cases hh : x e <;> simp [indicator,hh,hp]

omit [Fintype E] [DecidableEq E] in
private theorem eval_squarefree (p : MvPolynomial E ℝ) (x : Cube E) :
    evaluate p x = ∑ s ∈ p.support, p.coeff s * ∏ e ∈ s.support, indicator x e := by
  rw [evaluate,MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (p.coeff s * ·) (Finset.prod_congr rfl fun _ he => indicator_pow x he)

/-- Canonical Boolean multilinearization. Equal squarefree monomials combine in the ring,
including cancellation between terms with different original exponent vectors. -/
def multilinearize (p : MvPolynomial E ℝ) : MvPolynomial E ℝ :=
  ∑ s ∈ p.support, MvPolynomial.C (p.coeff s) * ∏ e ∈ s.support, MvPolynomial.X e

omit [Fintype E] [DecidableEq E] in
theorem evaluate_multilinearize (p : MvPolynomial E ℝ) (x : Cube E) :
    evaluate (multilinearize p) x = evaluate p x := by
  rw [eval_squarefree p, evaluate, multilinearize]
  simp

omit [Fintype E] [DecidableEq E] in
private theorem support_degree {p : MvPolynomial E ℝ} {s : E →₀ ℕ} (hs : s ∈ p.support) :
    s.support.card ≤ p.totalDegree := by
  have h := Finset.sum_le_sum (s := s.support) (f := fun _ => (1 : ℕ)) (g := fun e => s e)
    (fun _ he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he))
  exact (by simpa [Finsupp.sum] using h : s.support.card ≤ s.sum (fun _ n => n)).trans (MvPolynomial.le_totalDegree hs)

private theorem monomial_expansion (U : Finset E) (x : Cube E) :
    (∏ e ∈ U, indicator x e) =
      (1/2 : ℝ)^U.card * ∑ T ∈ U.powerset, character T x := by
  have h (e : E) : indicator x e = (1/2 : ℝ) * (1 + sign (x e)) := by
    cases he : x e <;> norm_num [indicator,sign,he]
  have hc (T : Finset E) : character T x = ∏ e ∈ T, sign (x e) := by simp [character]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add, hc]

/-- The Walsh coefficient obtained by expanding each squarefree edge monomial. -/
def coefficients (p : MvPolynomial E ℝ) (T : Finset E) : ℝ :=
  ∑ s ∈ p.support, if T ⊆ s.support then p.coeff s * (1/2 : ℝ)^s.support.card else 0

/-- Every ordinary polynomial of degree at most D has this explicit representation
in the degree-D character space, for every assignment of the input edges. -/
theorem polynomial_expansion (p : MvPolynomial E ℝ) (D : ℕ) (hd : p.totalDegree ≤ D) (x : Cube E) :
    expansion (degreeFamily D) (coefficients p) x = evaluate p x := by
  simp only [expansion,coefficients,Finset.sum_mul]
  rw [Finset.sum_comm,eval_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hU := (support_degree hs).trans hd
  let U := s.support
  have hsub : U.powerset ⊆ degreeFamily D := by
    intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hU⟩
  let a := p.coeff s * (1/2 : ℝ)^U.card
  have reduce : (∑ T ∈ degreeFamily D, (if T ⊆ U then a else 0) * character T x) =
      ∑ T ∈ U.powerset, a * character T x := by
    refine (Finset.sum_subset hsub (fun T _ hT => ?_)).symm.trans ?_
    · simp [Finset.mem_powerset.mpr.mt hT]
    · apply Finset.sum_congr rfl
      intro T hT
      rw [if_pos (Finset.mem_powerset.mp hT)]
  rw [reduce,← Finset.mul_sum,monomial_expansion]
  exact mul_assoc _ _ _

/-- A single Walsh character as an ordinary polynomial in edge indicators. -/
def walshPolynomial (T : Finset E) : MvPolynomial E ℝ :=
  ∏ e ∈ T, (MvPolynomial.C 2 * MvPolynomial.X e - 1)

theorem evaluate_walsh (T : Finset E) (x : Cube E) :
    evaluate (walshPolynomial T) x = character T x := by
  have h (e : E) : 2 * indicator x e - 1 = sign (x e) := by
    cases hh : x e <;> norm_num [indicator,sign,hh]
  simp [evaluate,walshPolynomial,character,h]

omit [Fintype E] [DecidableEq E] in
theorem degree_walsh (T : Finset E) : (walshPolynomial T).totalDegree ≤ T.card := by
  have h (e : E) : ((MvPolynomial.C 2 * MvPolynomial.X e - 1 : MvPolynomial E ℝ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simpa using (MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (MvPolynomial.X e))
    · simp
  exact (MvPolynomial.totalDegree_finsetProd ..).trans (by simpa using Finset.sum_le_sum (s := T) (fun e _ => h e))

/-- A table of coefficients in the degree-D Walsh basis is represented by a real
polynomial of total degree at most D. -/
def expansionPolynomial (D : ℕ) (c : Finset E → ℝ) : MvPolynomial E ℝ :=
  ∑ T ∈ degreeFamily D, MvPolynomial.C (c T) * walshPolynomial T

omit [DecidableEq E] in
theorem expansionPolynomial_degree (D : ℕ) (c : Finset E → ℝ) :
    (expansionPolynomial D c).totalDegree ≤ D := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun T hT => ?_)
  have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (c T)) (walshPolynomial T)
  exact (by simpa using h : (MvPolynomial.C (c T) * walshPolynomial T).totalDegree ≤ _).trans
    ((degree_walsh T).trans (Finset.mem_filter.mp hT).2)

theorem evaluate_expansionPolynomial (D : ℕ) (c : Finset E → ℝ) (x : Cube E) :
    evaluate (expansionPolynomial D c) x = expansion (degreeFamily D) c x := by
  simp only [evaluate,expansionPolynomial,map_sum,map_mul,MvPolynomial.eval_C,expansion]
  exact Finset.sum_congr rfl (fun T _ => congrArg (c T * ·) (evaluate_walsh T x))

/-- Equality of the spaces of graph functions used in the projection. -/
theorem degree_spaces_eq (D : ℕ) (f : Cube E → ℝ) :
    (∃ p : MvPolynomial E ℝ, p.totalDegree ≤ D ∧ evaluate p = f) ↔
    (∃ c : Finset E → ℝ, expansion (degreeFamily D) c = f) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coefficients p,funext (polynomial_expansion p D hp)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨expansionPolynomial D c,expansionPolynomial_degree D c,funext (evaluate_expansionPolynomial D c)⟩

omit [Fintype E] [DecidableEq E] in
/-- Multilinearization never increases syntactic total degree. -/
theorem totalDegree_multilinearize (p : MvPolynomial E ℝ) :
    (multilinearize p).totalDegree ≤ p.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  have hc := MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff s))
    (∏ e ∈ s.support, (MvPolynomial.X e : MvPolynomial E ℝ))
  have hpr := MvPolynomial.totalDegree_finsetProd s.support (fun e => (MvPolynomial.X e : MvPolynomial E ℝ))
  exact (by simpa using hc : _ ≤ (∏ e ∈ s.support, (MvPolynomial.X e : MvPolynomial E ℝ)).totalDegree).trans
    ((by simpa using hpr : _ ≤ s.support.card).trans (support_degree hs))

/-- The degree bound after genuine Boolean multilinearization may be used even
when the written polynomial contains large powers or cancellations. -/
theorem multilinear_expansion (p : MvPolynomial E ℝ) (D : ℕ)
    (hd : (multilinearize p).totalDegree ≤ D) :
    expansion (degreeFamily D) (coefficients (multilinearize p)) = evaluate p :=
  funext fun x => (polynomial_expansion _ D hd x).trans (evaluate_multilinearize p x)

/-- The same function-space equality using degree after Boolean multilinearization. -/
theorem multilinear_degree_spaces_eq (D : ℕ) (f : Cube E → ℝ) :
    (∃ p : MvPolynomial E ℝ, (multilinearize p).totalDegree ≤ D ∧ evaluate p = f) ↔
    (∃ c : Finset E → ℝ, expansion (degreeFamily D) c = f) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coefficients (multilinearize p),multilinear_expansion p D hp⟩
  · intro h
    obtain ⟨p,hp,hf⟩ := (degree_spaces_eq D f).mpr h
    exact ⟨p,(totalDegree_multilinearize p).trans hp,hf⟩

/-- Corollary in the paper's original input language: there is no weak refutation by
any real edge-indicator polynomials of the prescribed multilinear degree. -/
theorem no_weak_refutation {δ : ℝ} (hδ : 0 < δ) (k D : ℕ → ℕ) (hD : DegreeBound.admissible D)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ (p : (n : ℕ) → MvPolynomial (GraphLaw.Edge (Fin n)) ℝ) (B : ℝ), ∀ᶠ n in atTop,
      (multilinearize (p n)).totalDegree ≤ D n ∧
      uniform (evaluate (p n)) = 0 ∧ uniform (fun x => (evaluate (p n) x)^2) ≤ B ∧
      ∀ x, (GraphLaw.graph x).Colorable (k n) → 1 ≤ evaluate (p n) x := by
  rintro ⟨p,B,hp⟩
  apply Paper.no_weak_refutation hδ k D hD hk
  refine ⟨fun n => coefficients (multilinearize (p n)),B,?_⟩
  filter_upwards [hp] with n hn
  rw [multilinear_expansion (p n) (D n) hn.1]
  exact hn.2

end PlantedColoring.PolynomialBridge
