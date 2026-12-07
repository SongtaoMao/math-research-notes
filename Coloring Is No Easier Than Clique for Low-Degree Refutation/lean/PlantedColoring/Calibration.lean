import FixedPointTheorems.brouwer
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The limiting triangular moment map and the stability of its zero. -/
noncomputable section
namespace PlantedColoring.Calibration

abbrev Params (n : ℕ) := Fin n → ℝ

private theorem continuous_init (n : ℕ) :
    Continuous (fun x : Params (n + 1) => (Fin.init x : Params n)) :=
  continuous_pi fun i => continuous_apply i.castSucc

private theorem continuous_snoc {A : Type*} [TopologicalSpace A] {n : ℕ}
    {g : A → Params n} {t : A → ℝ} (hg : Continuous g) (ht : Continuous t) :
    Continuous (fun a : A => (Fin.snoc (g a) (t a) : Params (n+1))) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using ht
  · simpa only [Fin.snoc_castSucc, Function.comp_apply] using (continuous_pi_iff.mp hg j)

/-- Append the row d*x_last + p(previous coordinates) to an invertible
triangular system. Both it and its explicit inverse are continuous. -/
def appendRow {n : ℕ} (T : Params n ≃ₜ Params n) (d : ℝ) (hd : d ≠ 0)
    (p : Params n → ℝ) (hp : Continuous p) : Params (n+1) ≃ₜ Params (n+1) where
  toFun x := Fin.snoc (T (Fin.init x)) (d * x (Fin.last n) + p (Fin.init x))
  invFun y := Fin.snoc (T.symm (Fin.init y)) ((y (Fin.last n) - p (T.symm (Fin.init y))) / d)
  left_inv x := by
    simp only [Fin.init_snoc, Fin.snoc_last, Homeomorph.symm_apply_apply, add_sub_cancel_right]
    rw [mul_div_cancel_left₀ _ hd, Fin.snoc_init_self]
  right_inv y := by
    simp only [Fin.init_snoc, Fin.snoc_last, Homeomorph.apply_symm_apply]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd, sub_add_cancel, Fin.snoc_init_self]
  continuous_toFun := continuous_snoc (T.continuous.comp (continuous_init n))
    ((continuous_const.mul (continuous_apply _)).add (hp.comp (continuous_init n)))
  continuous_invFun := continuous_snoc (T.symm.continuous.comp (continuous_init n))
    (((continuous_apply _).sub (hp.comp (T.symm.continuous.comp (continuous_init n)))).div_const d)

/-- Data for all rows, ordered so that the nonlinear part sees only earlier coordinates. -/
inductive Rows : ℕ → Type
  | empty : Rows 0
  | append {n : ℕ} (prev : Rows n) (d : ℝ) (hd : d ≠ 0) (p : Params n → ℝ)
      (hp : Continuous p) : Rows (n+1)

/-- Successive substitution inverts every row of the system. -/
def limitMap : {n : ℕ} → Rows n → Params n ≃ₜ Params n
  | _, .empty => Homeomorph.refl _
  | _, .append prev d hd p hp => appendRow (limitMap prev) d hd p hp

@[simp] theorem last_coordinate {n : ℕ} (prev : Rows n) (d : ℝ) (hd : d ≠ 0)
    (p : Params n → ℝ) (hp : Continuous p) (x : Params (n+1)) :
    limitMap (.append prev d hd p hp) x (Fin.last n) = d * x (Fin.last n) + p (Fin.init x) := by
  simp [limitMap, appendRow]

abbrev cube (n : ℕ) := Set.Icc (-1 : Params n) 1

/-- A continuous moment map within one unit of the limit on the inverse image
of the cube has an exact zero there. Brouwer's theorem supplies the fixed point. -/
theorem zero_of_close {n : ℕ} (T : Params n ≃ₜ Params n) (M : Params n → Params n)
    (hM : Continuous M) (hclose : ∀ y ∈ cube n, ∀ i, |y i - M (T.symm y) i| ≤ 1) :
    ∃ β ∈ T.symm '' cube n, M β = 0 := by
  let f (y : cube n) : Params n := y.val - M (T.symm y.val)
  have hcont : Continuous f := continuous_subtype_val.sub
    (hM.comp (T.symm.continuous.comp continuous_subtype_val))
  have hinto (y : cube n) : f y ∈ cube n :=
    ⟨fun i => (abs_le.mp (hclose _ y.property i)).1,
     fun i => (abs_le.mp (hclose _ y.property i)).2⟩
  let selfMap : C(cube n, cube n) :=
    ⟨fun y => ⟨f y, hinto y⟩, hcont.subtype_mk hinto⟩
  have nonempty : (cube n).Nonempty :=
    ⟨0, (fun i => by change (-1 : ℝ) ≤ 0; norm_num),
         fun i => by change (0 : ℝ) ≤ 1; norm_num⟩
  obtain ⟨y,hy⟩ := brouwer_fixed_point (cube n) (convex_Icc _ _) isCompact_Icc nonempty selfMap
  refine ⟨T.symm y, ⟨y.val,y.property,rfl⟩, ?_⟩
  have he : y.val - M (T.symm y) = y.val := congrArg Subtype.val hy
  exact sub_eq_self.mp he

/-- One compact set contains the exact roots uniformly over the admissible k. -/
theorem uniform_calibration {n : ℕ} (rows : Rows n) (K : ℕ → ℕ → Prop)
    (M : ℕ → ℕ → Params n → Params n) (hM : ∀ N k, Continuous (M N k))
    (hclose : ∀ᶠ N in Filter.atTop, ∀ k, K N k → ∀ y ∈ cube n, ∀ i,
      |y i - M N k ((limitMap rows).symm y) i| ≤ 1) :
    ∃ B : Set (Params n), IsCompact B ∧
      ∀ᶠ N in Filter.atTop, ∀ k, K N k → ∃ β ∈ B, M N k β = 0 := by
  refine ⟨(limitMap rows).symm '' cube n, isCompact_Icc.image (limitMap rows).symm.continuous, ?_⟩
  exact hclose.mono fun N h k hk => zero_of_close _ _ (hM N k) (h k hk)

/-- A row with negative sign on its lower face and positive sign on its upper
face must vanish together with the other rows somewhere in the box. This
version also handles moment maps whose triangular coefficients vary with n. -/
theorem zero_of_face_signs {n : ℕ} (R : Params n) (hR : ∀ i, 0 < R i)
    (M : Params n → Params n) (hM : Continuous M)
    (hlo : ∀ x ∈ Set.Icc (-R) R, ∀ i, x i = -R i → M x i ≤ 0)
    (hhi : ∀ x ∈ Set.Icc (-R) R, ∀ i, x i = R i → 0 ≤ M x i) :
    ∃ x ∈ Set.Icc (-R) R, M x = 0 := by
  let B := Set.Icc (-R) R
  let f (x : B) (i : Fin n) := max (-R i) (min (R i) (x.val i - M x.val i))
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).comp continuous_subtype_val).sub
        ((continuous_apply i).comp (hM.comp continuous_subtype_val))))
  have hb (x : B) : f x ∈ B :=
    ⟨fun _ => le_max_left _ _, fun i => max_le (by linarith [hR i]) (min_le_left _ _)⟩
  let g : C(B,B) := ⟨fun x => ⟨f x,hb x⟩, hf.subtype_mk hb⟩
  have hne : B.Nonempty :=
    ⟨0, fun i => by change -R i ≤ 0; linarith [hR i], fun i => (hR i).le⟩
  obtain ⟨x,hx⟩ := brouwer_fixed_point B (convex_Icc _ _) isCompact_Icc hne g
  refine ⟨x.val,x.property,?_⟩
  funext i
  have he : max (-R i) (min (R i) (x.val i - M x.val i)) = x.val i :=
    congrArg (fun z : B => z.val i) hx
  have hl : -R i ≤ x.val i := x.property.1 i
  have hu : x.val i ≤ R i := x.property.2 i
  have h1 := hlo x.val x.property i
  have h2 := hhi x.val x.property i
  change M x.val i = 0
  rcases lt_trichotomy (M x.val i) 0 with h | h | h
  · have hir : x.val i < R i := lt_of_le_of_ne hu (fun hh => (not_lt_of_ge (h2 hh)) h)
    have hh : x.val i < min (R i) (x.val i - M x.val i) := lt_min hir (by linarith)
    linarith [le_max_right (-R i) (min (R i) (x.val i-M x.val i))]
  · exact h
  · have hil : -R i < x.val i := lt_of_le_of_ne hl (fun hh => (not_lt_of_ge (h1 hh.symm)) h)
    have hh : max (-R i) (min (R i) (x.val i - M x.val i)) < x.val i :=
      max_lt hil (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith

/-- Choose the sides successively. At row i, all earlier coordinates are already
bounded; no bound on a later side enters this choice. -/
theorem triangular_box {r : ℕ} (a : Params r) (ha : ∀ i, 0 < a i)
    (B : Fin r → ℝ → ℝ) :
    ∃ R T : Params r, (∀ i, 0 < R i) ∧ (∀ i, 0 ≤ T i) ∧
      (∀ i j : Fin r, j < i → R j ≤ T i) ∧
      ∀ i, B i (T i) + 1 ≤ a i * R i := by
  let seq : ℕ → ℝ := Nat.rec 1 (fun i x =>
    if hi : i < r then max x ((B ⟨i,hi⟩ x + 1) / a ⟨i,hi⟩) else x)
  have step (i : ℕ) : seq i ≤ seq (i+1) := by
    change seq i ≤ (if hi : i < r then max _ _ else _)
    split
    · exact le_max_left _ _
    · exact le_rfl
  have mono := monotone_nat_of_le_succ step
  have one (j : ℕ) : 1 ≤ seq j := mono (Nat.zero_le j)
  refine ⟨fun i => seq (i.val+1), fun i => seq i.val, fun i => by linarith [one (i.val+1)],
    fun i => by linarith [one i.val], fun _ _ h => mono h, ?_⟩
  intro i
  have upper : (B i (seq i.val)+1) / a i ≤ seq (i.val+1) := by
    change _ ≤ (if hi : i.val < r then max _ _ else _)
    rw [dif_pos i.isLt]
    exact le_max_right _ _
  simpa only [mul_comm (a i)] using (div_le_iff₀ (ha i)).mp upper

/-- Stable calibration on a single box, even if the lower-order coefficients
vary with the graph size. The error bound allows one unit for all discarded
terms. The diagonal slopes may vary over the box, with a common lower bound. -/
theorem zeros_of_triangular_bounds {r : ℕ} (a : Params r) (ha : ∀ i, 0 < a i)
    (B : Fin r → ℝ → ℝ) (K : ℕ → ℕ → Prop) (M : ℕ → ℕ → Params r → Params r)
    (cont : ∀ N k, Continuous (M N k))
    (rows : ∀ R T : Params r, (∀ i, 0 < R i) → (∀ i, 0 ≤ T i) →
      (∀ i j : Fin r, j < i → R j ≤ T i) →
      ∀ᶠ N in Filter.atTop, ∀ k, K N k → ∀ x ∈ Set.Icc (-R) R, ∀ i,
        ∃ slope, a i ≤ slope ∧ |M N k x i - slope*x i| ≤ B i (T i)+1) :
    ∃ R : Params r, (∀ i, 0 < R i) ∧
      ∀ᶠ N in Filter.atTop, ∀ k, K N k → ∃ x ∈ Set.Icc (-R) R, M N k x = 0 := by
  obtain ⟨R,T,hR,hT,leT,room⟩ := triangular_box a ha B
  refine ⟨R,hR,(rows R T hR hT leT).mono ?_⟩
  intro N h k hk
  apply zero_of_face_signs R hR _ (cont N k)
  · intro x hx i hi
    obtain ⟨s,hs,he⟩ := h k hk x hx i
    have bound := (abs_le.mp he).2
    rw [hi] at bound
    linarith [room i, mul_le_mul_of_nonneg_right hs (hR i).le]
  · intro x hx i hi
    obtain ⟨s,hs,he⟩ := h k hk x hx i
    have bound := (abs_le.mp he).1
    rw [hi] at bound
    linarith [room i, mul_le_mul_of_nonneg_right hs (hR i).le]

end PlantedColoring.Calibration
