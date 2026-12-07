import PlantedColoring.Fourier

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! The clipping estimate is split into a finite Walsh calculation, conversion
of a hypercontractive even-moment estimate to a tail estimate, and control of
the product of the edge means. -/
noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PlantedColoring.Clipping
open PlantedColoring.Fourier

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- For a fixed root, erasing that root from different copies preserves
distinctness of their Walsh supports. -/
theorem erase_root_injective (e : E) (I : Finset (Finset E))
    (h : ∀ S ∈ I, e ∈ S) : Set.InjOn (fun S : Finset E => S.erase e) I := by
  intro S hS T hT heq
  have eq' := congrArg (insert e) heq
  simpa [Finset.insert_erase (h S hS), Finset.insert_erase (h T hT)] using eq'

/-- If there are s vertices besides the endpoints of the root, the
coefficient of each distinct Walsh character is 1/q^(s+1). -/
def insertion (q : ℝ) (s : ℕ) (I : Finset (Finset E)) : Cube E → ℝ :=
  expansion I (fun _ => 1 / q^(s+1))

theorem insertion_square (q : ℝ) (s : ℕ) (I : Finset (Finset E)) :
    uniform (fun x => (insertion q s I x)^2) = I.card / (q^2)^(s+1) := by
  rw [insertion, expansion_norm]
  simp [pow_right_comm q (s+1) 2, div_eq_mul_inv]

theorem insertion_square_bound {q n K : ℝ} (s : ℕ) (I : Finset (Finset E))
    (hn : 0 < n) (hq : n ≤ q^2) (hcard : (I.card : ℝ) ≤ K*n^s) :
    uniform (fun x => (insertion q s I x)^2) ≤ K / n := by
  have hqp : 0 < q^2 := hn.trans_le hq
  rw [insertion_square, div_le_div_iff₀ (by positivity) hn]
  have hk : 0 ≤ K := by
    by_contra! h
    exact (not_lt_of_ge (show (0:ℝ) ≤ I.card by positivity))
      (hcard.trans_lt (mul_neg_of_neg_of_pos h (by positivity)))
  calc
    _ ≤ (K*n^s)*n := mul_le_mul_of_nonneg_right hcard hn.le
    _ = K*n^(s+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hq _) hk

/-- Cauchy--Schwarz on the finite shape set combines individual second
moments even when two different shapes have overlapping pilot supports. -/
theorem mixture_square_bound {H : Type*} (I : Finset H) (β K : H → ℝ)
    (G : H → Cube E → ℝ) {n : ℝ} (_hn : 0 < n)
    (hG : ∀ h ∈ I, uniform (fun x => (G h x)^2) ≤ K h / n) :
    uniform (fun x => (∑ h ∈ I, β h * G h x)^2) ≤
      (I.card : ℝ) * (∑ h ∈ I, (β h)^2 * K h) / n := by
  classical
  have hmean : ∀ {f g : Cube E → ℝ}, (∀ x, f x ≤ g x) → uniform f ≤ uniform g :=
    fun h => div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)
  calc
    _ ≤ uniform (fun x => (I.card : ℝ) * ∑ h ∈ I, (β h)^2 * (G h x)^2) := by
      apply hmean
      intro x
      simpa [mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq I
        (fun _ => (1:ℝ)) (fun h => β h * G h x)
    _ = (I.card : ℝ) * ∑ h ∈ I, (β h)^2 * uniform (fun x => (G h x)^2) := by
      rw [uniform_mul, uniform_sum]
      simp_rw [uniform_mul]
    _ ≤ (I.card : ℝ) * ∑ h ∈ I, (β h)^2 * (K h / n) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh =>
        mul_le_mul_of_nonneg_left (hG h hh) (sq_nonneg _)) (by positivity)
    _ = _ := by simp [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

variable {Ω : Type*} [Fintype Ω]

def eventMass (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical exact ∑ x, if P x then w x else 0

/-- Markov's inequality at the fixed clipping threshold, on the actual finite
sample space. Only nonnegativity of the weights is required. -/
theorem tail_of_even_moment (w S : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : ℕ) {B : ℝ} (hM : ∑ x, w x * S x ^ (2*p) ≤ B^p) :
    eventMass w (fun x => 1/2 < |S x|) ≤ (4*B)^p := by
  classical
  calc
    _ ≤ ∑ x, w x * (4*(S x)^2)^p := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : 1/2 < |S x|
      · simp only [h, if_true]
        have hsq : 1 ≤ 4*(S x)^2 := by nlinarith [sq_abs (S x), sq_nonneg (|S x|-1/2)]
        exact le_mul_of_one_le_right (hw x) (one_le_pow₀ hsq)
      · simp only [h, if_false]
        exact mul_nonneg (hw x) (pow_nonneg (by positivity : 0 ≤ 4*(S x)^2) p)
    _ = (4:ℝ)^p * ∑ x, w x * (S x)^(2*p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hM (by positivity)


/-- Each rooted embedding is specified by its rooted shape and by the labels
on its s other vertices. A surjective encoding suffices. -/
theorem rooted_support_count {X R : Type*} [DecidableEq X] (n s : ℕ)
    (I : Finset X) (roots : Finset R) (copy : R → (Fin s → Fin n) → X)
    (h : ∀ x ∈ I, ∃ r ∈ roots, ∃ t, copy r t = x) :
    I.card ≤ roots.card * n^s := by
  classical
  let pairs := roots ×ˢ (Finset.univ : Finset (Fin s → Fin n))
  have hsub : I ⊆ pairs.image (fun p => copy p.1 p.2) := by
    intro x hx
    obtain ⟨r,hr,t,ht⟩ := h x hx
    exact Finset.mem_image.mpr ⟨(r,t), Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, ht⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem abs_clip (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_of_good {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

/-- For the particular edge law a forced edge never clips, and an unforced
edge with a pilot correction of size at most one half never clips. -/
theorem good_edge {u z s : ℝ} (h : u = -1 ∨ (u = z/2+s ∧ |z| ≤ 1))
    (hs : |s| ≤ 1/2) : |u| ≤ 1 := by
  rcases h with rfl | ⟨rfl,hz⟩
  · norm_num
  · obtain ⟨h1,h2⟩ := abs_le.mp hs
    obtain ⟨h3,h4⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Clipping several factors incurs no error off the union of the single-edge
bad events. This weighted finite union estimate does not require independence. -/
theorem product_clipping_error {J : Type*} (F : Finset J) (w : Ω → ℝ)
    (u : J → Ω → ℝ) (bad : J → Ω → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ j ∈ F, ∀ x, |u j x| ≤ B)
    (hg : ∀ j ∈ F, ∀ x, ¬bad j x → |u j x| ≤ 1) :
    |(∑ x, w x * ∏ j ∈ F, u j x) - ∑ x, w x * ∏ j ∈ F, clip (u j x)| ≤
      (1+B^F.card) * ∑ j ∈ F, eventMass w (bad j) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |w x * (∏ j ∈ F, u j x) - w x * ∏ j ∈ F, clip (u j x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (1+B^F.card) * ∑ j ∈ F, (if bad j x then w x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hbad : ∃ j ∈ F, bad j x
      · obtain ⟨j,hj,hh⟩ := hbad
        have hwle : w x ≤ ∑ i ∈ F, (if bad i x then w x else 0) := by
          calc
            _ = (if bad j x then w x else 0) := (if_pos hh).symm
            _ ≤ _ := Finset.single_le_sum (f := fun i => if bad i x then w x else 0)
              (fun i _ => by split_ifs <;> first | exact hw x | exact le_rfl) hj
        have hu' : |∏ j ∈ F, u j x| ≤ B^F.card := by
          rw [Finset.abs_prod]
          simpa using Finset.prod_le_prod (fun i _ => abs_nonneg (u i x)) (fun i hi => hu i hi x)
        have hc : |∏ j ∈ F, clip (u j x)| ≤ 1 := by
          rw [Finset.abs_prod]
          simpa using Finset.prod_le_prod (fun i _ => abs_nonneg (clip (u i x))) (fun i _ => abs_clip (u i x))
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]
        calc
          _ ≤ w x * (1+B^F.card) := mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by linarith)) (hw x)
          _ = (1+B^F.card)*w x := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hwle (by positivity)
      · have hsame : ∏ j ∈ F, clip (u j x) = ∏ j ∈ F, u j x :=
          Finset.prod_congr rfl fun j hj => clip_of_good (hg j hj x (fun h => hbad ⟨j,hj,h⟩))
        rw [hsame, sub_self, abs_zero]
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact hw x | exact le_rfl
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold eventMass
      rw [Finset.sum_comm]


/-- Optimizing the even integer moment order. The input concerns all finite
moments; the resulting single-edge exponential tail is proved here.  The
variable L is log(n), so exp(L/ell) is n^(1/ell). -/
theorem optimize_even_moments (ell : ℕ) (hell : 1 ≤ ell) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ t : ℝ,
      (∀ p : ℕ, 1 ≤ p → t ≤ (A * (p:ℝ)^ell / Real.exp L)^p) →
      t ≤ Real.exp (-c * Real.exp ((ell:ℝ)⁻¹ * L)) := by
  let δ := Real.exp (-1) / (1 + A)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hδell : δ^ell ≤ δ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show ell ≠ 0 by omega)
    rw [hk, pow_succ]
    exact mul_le_of_le_one_left hδ.le (pow_le_one₀ hδ.le hδ1)
  have hf : A * δ^ell ≤ Real.exp (-1) := by
    calc
      _ ≤ (1+A) * δ := mul_le_mul (by linarith) hδell (by positivity) (by positivity)
      _ = _ := by dsimp [δ]; field_simp
  have he : 0 < (ell:ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have htop : Tendsto (fun L : ℝ => δ * Real.exp ((ell:ℝ)⁻¹*L)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (inv_pos.mpr he))).const_mul_atTop hδ
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [htop.eventually_ge_atTop 2] with L hL
  intro t ht
  let y := δ * Real.exp ((ell:ℝ)⁻¹*L)
  let p := ⌊y⌋₊
  have hy : 2 ≤ y := hL
  have hp : (p:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlow : y < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have h1p : 1 ≤ p := by exact_mod_cast (show (1:ℝ) ≤ p by linarith)
  have hyell : y^ell = δ^ell * Real.exp L := by
    dsimp [y]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    field_simp
  have hb : A * (p:ℝ)^ell / Real.exp L ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ A * y^ell := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) hA.le
      _ = (A*δ^ell) * Real.exp L := by rw [hyell]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
  calc
    t ≤ _ := ht p h1p
    _ ≤ Real.exp (-1)^p := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp (-(p:ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by apply Real.exp_le_exp.mpr; dsimp [y] at hy hlow; linarith


/-- The even-moment form of the Boolean hypercontractive inequality is the
external analytic input. V is the second moment of the pilot correction.
Its separate Walsh estimate provides hV. -/
theorem hypercontractive_markov (w S : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ell p : ℕ) {K V L : ℝ} (hV : V ≤ K / Real.exp L) (hV0 : 0 ≤ V)
    (hHC : ∑ x, w x * (S x)^(2*p) ≤ (((2*(p:ℝ))^ell)*V)^p) :
    eventMass w (fun x => 1/2 < |S x|) ≤
      ((4*(2:ℝ)^ell*K)*(p:ℝ)^ell / Real.exp L)^p := by
  have h := tail_of_even_moment w S hw p hHC
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  calc
    _ ≤ 4*((2*(p:ℝ))^ell*(K / Real.exp L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
    _ = _ := by rw [mul_pow]; ring

/-- All exponential prefactors in the product estimate are absorbed at
once. L is log(n); d ≤ L², and the total number of possible edges is at
most exp(2L). This recovers the exponent 1/(2 ell) when r=1/ell. -/
theorem absorb_prefactor {C c r : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, (d:ℝ) ≤ L^2 →
    (1 + Real.exp (C*L)^d) * Real.exp (2*L) * Real.exp (-c*Real.exp (r*L)) ≤
      Real.exp (-Real.exp ((r/2)*L)) := by
  have hK : 0 < 3+C := by linarith
  have hpoly := (isLittleO_pow_exp_pos_mul_atTop 3 hr).bound
    (show 0 < c/(2*(3+C)) by positivity)
  have hsm : (fun L : ℝ => Real.exp ((r/2)*L)) =o[atTop] fun L => Real.exp (r*L) := by
    simpa using isLittleO_exp_mul_rpow_of_lt 0 (a := r/2) (b := r) (by linarith)
  filter_upwards [hpoly, hsm.bound (show 0 < c/2 by positivity),
    eventually_ge_atTop (1:ℝ)] with L hpoly' hsm' hL
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (show 0 ≤ L^3 by positivity)] at hpoly' hsm'
  have hh : (3+C)*L^3 ≤ c*Real.exp (r*L)/2 := by
    calc
      _ ≤ (3+C) * (c/(2*(3+C))*Real.exp (r*L)) :=
        mul_le_mul_of_nonneg_left hpoly' hK.le
      _ = _ := by field_simp
  intro d hd
  have hpos : 0 ≤ (d:ℝ)*(C*L) := by positivity
  have hea : 1 ≤ Real.exp ((d:ℝ)*(C*L)) := Real.one_le_exp hpos
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hpoly2 : L ≤ L^3 := by nlinarith [mul_nonneg (show 0 ≤ L^2-1 by nlinarith) (show 0 ≤ L by linarith)]
  have hCd : (d:ℝ)*(C*L) ≤ C*L^3 := by
    calc
      _ ≤ L^2*(C*L) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ (Real.exp 1*Real.exp ((d:ℝ)*(C*L))) * Real.exp (2*L) * Real.exp (-c*Real.exp (r*L)) := by
      gcongr
      calc
        _ ≤ 2*Real.exp ((d:ℝ)*(C*L)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hL, hpoly2, hCd, hh, hsm']


/-- A joint finite model may contain both auxiliary colors and independent
pilot signs. The only analytic input hHC is the usual degree-ell Boolean
hypercontractive estimate at even moment orders, applied to the correction
S. No tail probability or clipping-error estimate is a hypothesis. -/
theorem clipping_error_eventually {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (w : (n : ℕ) → Ω n → ℝ) (F : (n : ℕ) → Finset (J n))
    (u S : (n : ℕ) → J n → Ω n → ℝ) (ell : ℕ) (hell : 1 ≤ ell)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hw : ∀ n x, 0 ≤ w n x)
    (hd : ∀ᶠ n in atTop, ((F n).card:ℝ) ≤ (Real.log n)^2)
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ x,
      |u n j x| ≤ Real.exp (C*Real.log n))
    (hmodel : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ x, u n j x = -1 ∨
      ∃ z : ℝ, u n j x = z/2 + S n j x ∧ |z| ≤ 1)
    (hV : ∀ᶠ n in atTop, ∀ j ∈ F n,
      (∑ x, w n x * (S n j x)^2) ≤ K / (n:ℝ))
    (hHC : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ p : ℕ, 1 ≤ p →
      (∑ x, w n x * (S n j x)^(2*p)) ≤
        (((2*(p:ℝ))^ell)*(∑ x, w n x * (S n j x)^2))^p) :
    ∀ᶠ n in atTop,
      |(∑ x, w n x * ∏ j ∈ F n, u n j x) -
        ∑ x, w n x * ∏ j ∈ F n, clip (u n j x)| ≤
        Real.exp (-(n:ℝ)^((2*(ell:ℝ))⁻¹)) := by
  classical
  let r := (ell:ℝ)⁻¹
  have he : 0 < (ell:ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hr : 0 < r := inv_pos.mpr he
  have htop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨c,hc,hopt⟩ := optimize_even_moments ell hell
    (show 0 < 4*(2:ℝ)^ell*K by positivity)
  have habs := absorb_prefactor hC hc hr
  filter_upwards [hd, hu, hmodel, hV, hHC, htop.eventually hopt, htop.eventually habs,
    eventually_ge_atTop (1:ℕ)] with n hd' hu' hmod hV' hHC' hop ha hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let L := Real.log (n:ℝ)
  let bad := fun (j : J n) (x : Ω n) => 1/2 < |S n j x|
  have hgood : ∀ j ∈ F n, ∀ x, ¬bad j x → |u n j x| ≤ 1 := by
    intro j hj x hg
    rcases hmod j hj x with h | ⟨z,hz,hz'⟩
    · rw [h]; norm_num
    · exact good_edge (Or.inr ⟨hz,hz'⟩) (le_of_not_gt hg)
  have hprob : ∀ j ∈ F n, eventMass (w n) (bad j) ≤
      Real.exp (-c*Real.exp (r*L)) := by
    intro j hj
    apply hop
    intro p hp
    apply hypercontractive_markov (w n) (S n j) (hw n) ell p
      (V := ∑ x, w n x * (S n j x)^2)
    · simpa [Real.exp_log hn0] using hV' j hj
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hw n x) (sq_nonneg _)
    · exact hHC' j hj p hp
  have hcard : ((F n).card:ℝ) ≤ Real.exp (2*L) := by
    have hL0 : 0 ≤ L := Real.log_nonneg hn1
    have hLle : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hh := pow_le_pow_left₀ hL0 hLle 2
    rw [← Real.exp_nat_mul] at hh
    exact hd'.trans (by simpa using hh)
  calc
    _ ≤ (1+Real.exp (C*L)^(F n).card) * ∑ j ∈ F n, eventMass (w n) (bad j) :=
      product_clipping_error (F n) (w n) (u n) bad (Real.exp_pos _).le (hw n) hu' hgood
    _ ≤ (1+Real.exp (C*L)^(F n).card) *
        (((F n).card:ℝ)*Real.exp (-c*Real.exp (r*L))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using Finset.sum_le_sum hprob
    _ ≤ (1+Real.exp (C*L)^(F n).card) * Real.exp (2*L) * Real.exp (-c*Real.exp (r*L)) := by
      rw [← mul_assoc]
      gcongr
    _ ≤ Real.exp (-Real.exp ((r/2)*L)) := ha _ hd'
    _ = _ := by
      rw [Real.rpow_def_of_pos hn0]
      congr 3
      dsimp [r,L]
      ring


/-- A normalized independent color factor has no effect on any function of
the pilot signs, in particular on the second and every even moment. -/
theorem lift_pilot_mean {T : Type*} [Fintype T] (color : T → ℝ)
    (hcolor : ∑ t, color t = 1) (f : Cube E → ℝ) :
    (∑ x : T × Cube E, color x.1 / (2:ℝ)^Fintype.card E * f x.2) = uniform f := by
  rw [Fintype.sum_prod_type]
  simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hcolor, one_mul, Finset.mul_sum]
  unfold uniform
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private lemma abs_character (S : Finset E) (x : Cube E) : |character S x| = 1 := by
  classical
  unfold character
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro e _
  split_ifs
  · cases x e <;> norm_num [sign]
  · norm_num

theorem insertion_abs_bound {q : ℝ} (hq : 1 ≤ q) (s : ℕ)
    (I : Finset (Finset E)) (x : Cube E) : |insertion q s I x| ≤ I.card := by
  calc
    _ ≤ ∑ S ∈ I, |1 / q^(s+1) * character S x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro S _
      rw [abs_mul, abs_character, mul_one, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hq) |>.trans_eq (by norm_num)
    _ = _ := by simp

/-- Uniform deterministic polynomial envelope on a bounded parameter box.
The constant bound on the box, weighted by the rooted-copy count, is fixed,
so n ≥ 1+sum |β|K holds eventually. The exponent v bounds the number of
vertices other than the two endpoints. -/
theorem deterministic_edge_bound {H : Type*} (shapes : Finset H) (s : H → ℕ)
    (I : H → Finset (Finset E)) (β K : H → ℝ) {q n : ℝ} (hq : 1 ≤ q)
    (v : ℕ) (hv : ∀ h ∈ shapes, s h ≤ v) (hn : 1 ≤ n)
    (hcard : ∀ h ∈ shapes, ((I h).card : ℝ) ≤ K h * n^(s h))
    (hK : ∀ h ∈ shapes, 0 ≤ K h)
    (hsize : 1 + ∑ h ∈ shapes, |β h| * K h ≤ n) (x : Cube E) {u : ℝ}
    (hlaw : u = -1 ∨ ∃ z : ℝ, |z| ≤ 1 ∧
      u = z/2 + ∑ h ∈ shapes, β h * insertion q (s h) (I h) x) :
    |u| ≤ n^(v+1) := by
  have hn1 := one_le_pow₀ hn (n := v)
  rcases hlaw with rfl | ⟨z,hz,rfl⟩
  · simpa using one_le_pow₀ hn (n := v+1)
  have hsum : |∑ h ∈ shapes, β h * insertion q (s h) (I h) x| ≤
      (∑ h ∈ shapes, |β h| * K h) * n^v := by
    calc
      _ ≤ ∑ h ∈ shapes, |β h * insertion q (s h) (I h) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ shapes, (|β h| * K h)*n^v := by
        apply Finset.sum_le_sum
        intro h hh
        rw [abs_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (insertion_abs_bound hq (s h) (I h) x).trans
        exact (hcard h hh).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hn (hv h hh)) (hK h hh))
      _ = _ := (Finset.sum_mul ..).symm
  calc
    _ ≤ |z/2| + |∑ h ∈ shapes, β h * insertion q (s h) (I h) x| := abs_add_le .. 
    _ ≤ (1 + ∑ h ∈ shapes, |β h| * K h) * n^v := by rw [abs_div] ; norm_num; nlinarith only [hz,hn1,hsum]
    _ ≤ n*n^v := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by ring

/-- The insertion counting bound yields the required second moment for the
independent pilot mixture, with an explicit constant depending only on the
finite shape set and its coefficients. -/
theorem insertion_mixture_bound {H : Type*} (shapes : Finset H) (s : H → ℕ)
    (I : H → Finset (Finset E)) (β K : H → ℝ) {q n : ℝ}
    (hn : 0 < n) (hq : n ≤ q^2)
    (hcard : ∀ h ∈ shapes, ((I h).card:ℝ) ≤ K h*n^(s h)) :
    uniform (fun x => (∑ h ∈ shapes, β h * insertion q (s h) (I h) x)^2) ≤
      (shapes.card:ℝ) * (∑ h ∈ shapes, (β h)^2 * K h) / n :=
  mixture_square_bound shapes β K _ hn
    (fun h hh => insertion_square_bound (s h) (I h) hn hq (hcard h hh))

end PlantedColoring.Clipping
