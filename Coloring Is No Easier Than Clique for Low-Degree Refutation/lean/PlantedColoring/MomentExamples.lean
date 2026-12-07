import PlantedColoring.RowDecomposition
import PlantedColoring.Equivariance

/-! The two disjoint triangles in the cumulant example use a common nonconstant
Walsh character. All terms below are choices in the actual edge expansion. -/
noncomputable section
open scoped BigOperators Classical
namespace PlantedColoring.MomentExamples
open GraphLaw Fourier RawExpansion DiagramMoments Finset

abbrev V6 := Fin 6
abbrev E6 := Edge V6

private def edge6 (a b : V6) (h : a < b) : E6 := ⟨(a,b),h⟩
local macro "ed(" a:num "," b:num ")" : term => `(edge6 $a $b (by decide))

def leftCycle : Finset E6 := {ed(0,1), ed(1,2), ed(2,5), ed(3,5), ed(0,3)}
def rightCycle : Finset E6 := {ed(3,4), ed(4,5), ed(2,5), ed(0,2), ed(0,3)}
def common : Finset E6 := {ed(0,2),ed(2,5),ed(3,5),ed(0,3)}

variable {H : Type*} (A : Copies V6 H) (i : H)

private def insertAt {e : E6} {K : Finset E6} (hK : K ∈ A i) (he : e ∈ K) :
    Choice A e := .inr ⟨i,K,Finset.mem_filter.mpr ⟨hK,he⟩⟩

private def pilotAt {q : ℕ} (ord : H → ℕ) (β : H → ℝ) (c : V6 → Fin q)
    (z : Cube E6) (e : E6) : ℝ := value ord β c z (.inl true : Choice A e)

/-- The left component selects its five-cycle at edge 01 and the two singleton pilots. -/
def leftTerm (hK : leftCycle ∈ A i) {q : ℕ} (ord : H → ℕ) (β : H → ℝ)
    (x : (V6 → Fin q) × Cube E6) : ℝ :=
  value ord β x.1 x.2 (insertAt A i hK (show ed(0,1) ∈ leftCycle by decide)) *
    pilotAt A ord β x.1 x.2 ed(0,2) * pilotAt A ord β x.1 x.2 ed(1,2)

/-- The right component selects its five-cycle at edge 34 and the two singleton pilots. -/
def rightTerm (hK : rightCycle ∈ A i) {q : ℕ} (ord : H → ℕ) (β : H → ℝ)
    (x : (V6 → Fin q) × Cube E6) : ℝ :=
  value ord β x.1 x.2 (insertAt A i hK (show ed(3,4) ∈ rightCycle by decide)) *
    pilotAt A ord β x.1 x.2 ed(3,5) * pilotAt A ord β x.1 x.2 ed(4,5)

private def colors {q : ℕ} (c : V6 → Fin q) (a b d : V6) : ℝ :=
  if c a ≠ c b ∧ c a ≠ c d ∧ c b ≠ c d then 1 else 0

private def coeff (q : ℕ) (ord : H → ℕ) (β : H → ℝ) (j : H) : ℝ :=
  β j * (q:ℝ) ^ (1 - (ord j:ℤ)) / 4

private theorem sign_square (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

private theorem color_factors {q : ℕ} (c : V6 → Fin q) (a b d : V6) :
    (if c a = c b then (0:ℝ) else 1) * (if c a = c d then (0:ℝ) else 1) *
      (if c b = c d then (0:ℝ) else 1) = colors c a b d := by
  simp only [colors]; split_ifs <;> simp_all

set_option maxRecDepth 3000 in
private theorem left_factor (hK : leftCycle ∈ A i) {q : ℕ} (ord : H → ℕ) (β : H → ℝ)
    (c : V6 → Fin q) (z : Cube E6) :
    leftTerm A i hK ord β (c,z) =
      (coeff q ord β i * colors c 0 1 2) * character common z := by
  rw [← color_factors]
  have her : leftCycle.erase ed(0,1) = {ed(1,2),ed(2,5),ed(3,5),ed(0,3)} := by decide
  simp only [leftTerm,pilotAt,value,scalar,indicator,forced,pilots,insertAt,her,
    Bool.false_eq_true,if_false,Finset.prod_singleton,character,Finset.prod_ite_mem_eq,coeff]
  simp (disch := decide) only [common,Finset.prod_insert,Finset.prod_singleton]
  let I (a b : V6) : ℝ := if c a = c b then 0 else 1
  let t (e : E6) := sign (z e)
  change ((β i * (q:ℝ)^(1 - (ord i:ℤ)) * I 0 1) * (t ed(1,2) * (t ed(2,5) * (t ed(3,5) * t ed(0,3))))) *
    ((1/2 * I 0 2) * t ed(0,2)) * ((1/2 * I 1 2) * t ed(1,2)) =
    ((β i * (q:ℝ)^(1 - (ord i:ℤ)) / 4) * (I 0 1 * I 0 2 * I 1 2)) * (t ed(0,2) * (t ed(2,5) * (t ed(3,5) * t ed(0,3))))
  have h : t ed(1,2)^2 = 1 := sign_square _
  linear_combination (β i * (q:ℝ)^(1 - (ord i:ℤ)) / 4) * I 0 1 * I 0 2 * I 1 2 * (t ed(0,2) * (t ed(2,5) * (t ed(3,5) * t ed(0,3)))) * h

set_option maxRecDepth 3000 in
private theorem right_factor (hK : rightCycle ∈ A i) {q : ℕ} (ord : H → ℕ) (β : H → ℝ)
    (c : V6 → Fin q) (z : Cube E6) :
    rightTerm A i hK ord β (c,z) =
      (coeff q ord β i * colors c 3 4 5) * character common z := by
  rw [← color_factors]
  have her : rightCycle.erase ed(3,4) = {ed(4,5),ed(2,5),ed(0,2),ed(0,3)} := by decide
  simp only [rightTerm,pilotAt,value,scalar,indicator,forced,pilots,insertAt,her,
    Bool.false_eq_true,if_false,Finset.prod_singleton,character,Finset.prod_ite_mem_eq,coeff]
  simp (disch := decide) only [common,Finset.prod_insert,Finset.prod_singleton]
  let I (a b : V6) : ℝ := if c a = c b then 0 else 1
  let t (e : E6) := sign (z e)
  change ((β i * (q:ℝ)^(1 - (ord i:ℤ)) * I 3 4) * (t ed(4,5) * (t ed(2,5) * (t ed(0,2) * t ed(0,3))))) *
    ((1/2 * I 3 5) * t ed(3,5)) * ((1/2 * I 4 5) * t ed(4,5)) =
    ((β i * (q:ℝ)^(1 - (ord i:ℤ)) / 4) * (I 3 4 * I 3 5 * I 4 5)) * (t ed(0,2) * (t ed(2,5) * (t ed(3,5) * t ed(0,3))))
  have h : t ed(4,5)^2 = 1 := sign_square _
  linear_combination (β i * (q:ℝ)^(1 - (ord i:ℤ)) / 4) * I 3 4 * I 3 5 * I 4 5 * (t ed(0,2) * (t ed(2,5) * (t ed(3,5) * t ed(0,3)))) * h

private theorem avg_common : avg (character common) = 0 := by
  have h := character_orthogonal common ∅
  have hn : common ≠ ∅ := by decide
  simpa [uniform,avg,hn,Fintype.card_fun] using h

private theorem char_square (z : Cube E6) : character common z ^ 2 = 1 := by
  simp [character,←Finset.prod_pow,sign_square]

/-- The actual two summands are centered but have a strictly positive joint expectation. -/
theorem shared_five_cycles (hl : leftCycle ∈ A i) (hr : rightCycle ∈ A i) {q : ℕ}
    (hq : 3 ≤ q) (ord : H → ℕ) (β : H → ℝ) (hb : β i ≠ 0) :
    avg (leftTerm A i hl (q:=q) ord β) = 0 ∧
    avg (rightTerm A i hr (q:=q) ord β) = 0 ∧
    0 < avg (fun x => leftTerm A i hl (q:=q) ord β x * rightTerm A i hr ord β x) := by
  let _ : NeZero q := ⟨by omega⟩
  have hl' (x : (V6 → Fin q) × Cube E6) := left_factor A i hl ord β x.1 x.2
  have hr' (x : (V6 → Fin q) × Cube E6) := right_factor A i hr ord β x.1 x.2
  constructor
  · simp_rw [show leftTerm A i hl (q:=q) ord β =
        (fun x => (coeff q ord β i * colors x.1 0 1 2) * character common x.2) from funext hl']
    rw [avg_prod (fun c => coeff q ord β i * colors c 0 1 2) (character common),avg_common,mul_zero]
  constructor
  · simp_rw [show rightTerm A i hr (q:=q) ord β =
        (fun x => (coeff q ord β i * colors x.1 3 4 5) * character common x.2) from funext hr']
    rw [avg_prod (fun c => coeff q ord β i * colors c 3 4 5) (character common),avg_common,mul_zero]
  have hf (x : (V6 → Fin q) × Cube E6) :
      leftTerm A i hl ord β x * rightTerm A i hr ord β x =
        (coeff q ord β i)^2 * colors x.1 0 1 2 * colors x.1 3 4 5 := by
    rw [hl' x,hr' x]
    linear_combination (coeff q ord β i)^2 * colors x.1 0 1 2 * colors x.1 3 4 5 * char_square x.2
  simp_rw [hf]
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  apply Finset.sum_pos'
  · intro x _; unfold colors; split_ifs <;> positivity
  · let c : V6 → Fin q := fun u => ⟨u.val % 3, lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hq⟩
    refine ⟨(c,fun _ => false),Finset.mem_univ _,?_⟩
    have hc : coeff q ord β i ≠ 0 := by
      unfold coeff
      exact div_ne_zero (mul_ne_zero hb (zpow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega)))) (by norm_num)
    have hleft : colors c 0 1 2 = 1 := by
      unfold colors; apply if_pos; exact ⟨by intro h; have := congrArg Fin.val h; simp [c] at this,
        by intro h; have := congrArg Fin.val h; simp [c] at this,
        by intro h; have := congrArg Fin.val h; simp [c] at this⟩
    have hright : colors c 3 4 5 = 1 := by
      unfold colors; apply if_pos; exact ⟨by intro h; have := congrArg Fin.val h; simp [c] at this,
        by intro h; have := congrArg Fin.val h; simp [c] at this,
        by intro h; have := congrArg Fin.val h; simp [c] at this⟩
    simpa [hleft,hright] using sq_pos_of_ne_zero hc


/-- Concrete five-cycle template and its two embeddings, with no copy-membership hypotheses. -/
def cycleTemplate : Finset (Edge (Fin 5)) :=
  {⟨(0,1),by decide⟩,⟨(1,2),by decide⟩,⟨(2,3),by decide⟩,⟨(3,4),by decide⟩,⟨(0,4),by decide⟩}

private def mapLeft (x : Fin 5) : Fin 6 :=
  match x.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 3

private def mapRight (x : Fin 5) : Fin 6 :=
  match x.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 2 | _ => 0

def fiveCopies (_ : Unit) : Finset (Finset E6) := MomentMap.copies 6 cycleTemplate

theorem left_is_copy : leftCycle ∈ fiveCopies () := by
  apply (MomentMap.mem_copies _ _).mpr
  let f : Fin 5 ↪ Fin 6 := ⟨mapLeft,by decide⟩
  exact ⟨f,by decide⟩

theorem right_is_copy : rightCycle ∈ fiveCopies () := by
  apply (MomentMap.mem_copies _ _).mpr
  let f : Fin 5 ↪ Fin 6 := ⟨mapRight,by decide⟩
  exact ⟨f,by decide⟩

theorem two_triangles_example {q : ℕ} (hq : 3 ≤ q) {b : ℝ} (hb : b ≠ 0) :
    let L := leftTerm fiveCopies () left_is_copy (q:=q) (fun _ => 5) (fun _ => b)
    let R := rightTerm fiveCopies () right_is_copy (q:=q) (fun _ => 5) (fun _ => b)
    avg L = 0 ∧ avg R = 0 ∧ 0 < avg (fun x => L x * R x) :=
  shared_five_cycles fiveCopies () left_is_copy right_is_copy hq _ _ hb


def leftTriangle : Finset E6 := {ed(0,1),ed(0,2),ed(1,2)}
def rightTriangle : Finset E6 := {ed(3,4),ed(3,5),ed(4,5)}

/-- Vertex counts in the two-triangle example: the roots are disjoint, all
inserted vertices are already roots, and the two copy costs add up to eight. -/
theorem example_incidence_counts :
    Disjoint (LeadingPatterns.edgeVertices leftTriangle) (LeadingPatterns.edgeVertices rightTriangle) ∧
    (LeadingPatterns.edgeVertices (leftTriangle ∪ rightTriangle)).card = 6 ∧
    (LeadingPatterns.edgeVertices (leftCycle ∪ rightCycle) \
      LeadingPatterns.edgeVertices (leftTriangle ∪ rightTriangle)).card = 0 ∧
    ((LeadingPatterns.edgeVertices leftCycle).card-1) + ((LeadingPatterns.edgeVertices rightCycle).card-1) = 8 := by
  decide

end PlantedColoring.MomentExamples

