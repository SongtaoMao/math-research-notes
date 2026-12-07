import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final counting and limiting argument of the low-degree coloring theorem.
The inputs are the count of edge patterns in each (d,v) cell and a pointwise
moment estimate. All estimates on the degree sequence and their limiting
consequences are proved below. -/

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PlantedColoring.DegreeBound

def logSize (n : ℕ) : ℝ := Real.log n

def scale (n : ℕ) : ℝ := (logSize n / Real.log (logSize n))^2

def admissible (D : ℕ → ℕ) : Prop := (fun n => (D n : ℝ)) =o[atTop] scale

private theorem logSize_top : Tendsto logSize atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_top : Tendsto (fun n => Real.log (logSize n)) atTop atTop :=
  Real.tendsto_log_atTop.comp logSize_top

/-- A consequence of the stated degree range used to bound the number of cells. -/
theorem degree_le_log_sq {D : ℕ → ℕ} (hD : admissible D) :
    ∀ᶠ n in atTop, (D n : ℝ) ≤ (logSize n)^2 := by
  filter_upwards [hD.bound (show (0:ℝ) < 1 by norm_num),
    logSize_top.eventually_ge_atTop 1, loglog_top.eventually_ge_atTop 1] with n hn hL hl
  simp only [Real.norm_eq_abs, Nat.abs_cast, one_mul, scale, abs_sq] at hn
  have hd : 0 ≤ logSize n / Real.log (logSize n) := div_nonneg (by linarith) (by linarith)
  have hle : logSize n / Real.log (logSize n) ≤ logSize n := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ logSize n) (by linarith : 0 ≤ Real.log (logSize n)-1)]
  exact hn.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (by linarith : 0 ≤ logSize n) hd)])

/-- The entropy factor sqrt(D) log(C max(1,D)) is little-o of log(n).
The max handles zero degrees without ever taking a logarithm of zero. -/
theorem entropy_littleO {D : ℕ → ℕ} (hD : admissible D) {C : ℝ} (hC : 1 ≤ C) :
    (fun n => Real.sqrt (D n) * Real.log (C * max 1 (D n : ℝ))) =o[atTop] logSize := by
  apply Asymptotics.IsLittleO.of_bound
  intro a ha
  filter_upwards [hD.bound (show 0 < (a/3)^2 by positivity), degree_le_log_sq hD,
    logSize_top.eventually_ge_atTop C, loglog_top.eventually_ge_atTop 1] with n hd hDs hL hl
  let L := logSize n
  have hL1 : 1 ≤ L := hC.trans hL
  have hLp : 0 < L := by linarith
  have hlp : 0 < Real.log L := by dsimp [L]; linarith
  have hlog : Real.log (C * max 1 (D n : ℝ)) ≤ 3 * Real.log L := by
    have hm : max 1 (D n : ℝ) ≤ L^2 := max_le (by nlinarith) hDs
    have hc : C * max 1 (D n : ℝ) ≤ L^3 := by
      calc
        _ ≤ L * L^2 := mul_le_mul hL hm (by positivity) hLp.le
        _ = _ := by ring
    calc
      _ ≤ Real.log (L^3) := Real.log_le_log (by positivity) hc
      _ = _ := by rw [Real.log_pow]; norm_num
  simp only [Real.norm_eq_abs, Nat.abs_cast, scale, abs_sq] at hd
  change (D n : ℝ) ≤ (a/3)^2 * (L / Real.log L)^2 at hd
  have hroot : Real.sqrt (D n) ≤ a/3 * (L/Real.log L) := by
    calc
      _ ≤ Real.sqrt ((a/3 * (L/Real.log L))^2) :=
        Real.sqrt_le_sqrt (by nlinarith [hd])
      _ = _ := by rw [Real.sqrt_sq (by positivity)]
  have hnon : 0 ≤ Real.log (C * max 1 (D n : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC (le_max_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnon),
    abs_of_nonneg hLp.le]
  calc
    _ ≤ (a/3*(L/Real.log L))*(3*Real.log L) :=
      mul_le_mul hroot hlog hnon (by positivity)
    _ = a * L := by field_simp

/-- The polynomial prefactor for all (edge count,vertex count) cells
is negligible compared to n raised to any negative fixed power. -/
theorem degree_prefactor_tends_zero {D : ℕ → ℕ} (hD : admissible D) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => 2 * (D n : ℝ)^2 * Real.exp (-e * logSize n)) atTop (𝓝 0) := by
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 e he).comp logSize_top
  have htail : Tendsto (fun n => 2 * ((logSize n)^4 * Real.exp (-e * logSize n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hbase.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ htail
  filter_upwards [degree_le_log_sq hD] with n hn
  have hd : (D n : ℝ)^2 ≤ (logSize n)^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (logSize n)^2 + (D n : ℝ) by positivity)]
  calc
    _ ≤ 2 * (logSize n)^4 * Real.exp (-e * logSize n) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by ring

/-- All live cells are contained in this rectangle; impossible cells may have
an empty set of graphs. -/
def cells (D : ℕ) := Finset.Icc 1 D ×ˢ Finset.Icc 1 (2*D)

theorem cells_card (D : ℕ) : (cells D).card = 2*D^2 := by
  simp [cells, Finset.card_product]
  ring


/-- For simple shapes, d ≤ v² and d ≤ D imply d/v ≤ sqrt(D).
This weaker constant than 1/sqrt(2) has the same asymptotic effect. -/
private lemma edge_cost {d v D A : ℝ} (hd : 1 ≤ d) (hv : 0 ≤ v) (hdv : d ≤ v^2)
    (hD : d ≤ D) (hA : 2 ≤ A) :
    d * Real.log (A*d) ≤ v * (Real.sqrt D * Real.log (A * max 1 D)) := by
  have hsr : Real.sqrt d ≤ v := (Real.sqrt_le_iff).2 ⟨hv,hdv⟩
  have hsD := Real.sqrt_le_sqrt hD
  have he : d ≤ v * Real.sqrt D := by
    calc
      d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ _ := mul_le_mul hsr hsD (Real.sqrt_nonneg _) hv
  have hl : Real.log (A*d) ≤ Real.log (A * max 1 D) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (hD.trans (le_max_right _ _)) (by linarith))
  calc
    _ ≤ (v * Real.sqrt D) * Real.log (A * max 1 D) :=
      mul_le_mul he hl (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hd)) (by positivity)
    _ = _ := by ring

/-- Squared mass of the graph moments, explicitly summed by edge and vertex
count. The individual count and moment bounds are written in exponential
form, so n^v means exp(v log n). -/
def mass {α : Type*} (D : ℕ) (G : ℕ × ℕ → Finset α) (m : α → ℝ) : ℝ :=
  ∑ p ∈ cells D, ∑ g ∈ G p, (m g)^2

private theorem square_exp {x b : ℝ} (h : |x| ≤ Real.exp b) :
    x^2 ≤ Real.exp (2*b) := by
  rw [two_mul, Real.exp_add, ← sq, ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The per-shape moment bound and the number of possible shapes imply a
finite tail bound. The constant A dominates 2. -/
theorem mass_bound {α : Type*} (D : ℕ) (G : ℕ × ℕ → Finset α) (m : α → ℝ)
    {A e L : ℝ} (hA : 2 ≤ A) (he : 0 ≤ e) (hL : 0 ≤ L)
    (hbudget : (2 + 2*A) * (Real.sqrt (D:ℝ) * Real.log (A*max 1 (D:ℝ))) ≤ e*L/2)
    (hshape : ∀ p ∈ cells D, (G p).Nonempty →
      2 ≤ p.2 ∧ p.2 ≤ 2*p.1 ∧ p.1 ≤ p.2^2)
    (hcount : ∀ p ∈ cells D, ((G p).card : ℝ) ≤
      Real.exp ((p.2:ℝ)*L + 2*(p.1:ℝ)*Real.log (p.2:ℝ)))
    (hmom : ∀ p ∈ cells D, ∀ g ∈ G p, |m g| ≤
      Real.exp (A*(p.1:ℝ)*Real.log (A*(p.1:ℝ)) - (1+e)*(p.2:ℝ)*L/2)) :
    mass D G m ≤ 2*(D:ℝ)^2 * Real.exp (-e*L) := by
  classical
  have each : ∀ p ∈ cells D, (∑ g ∈ G p, (m g)^2) ≤ Real.exp (-e*L) := by
    intro p hp
    by_cases hne : (G p).Nonempty
    · obtain ⟨hv,hvd,hdv⟩ := hshape p hp hne
      have hdd := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1)
      have hd : (1:ℝ) ≤ p.1 := by exact_mod_cast hdd.1
      have hdD : (p.1:ℝ) ≤ D := by exact_mod_cast hdd.2
      have hv' : (2:ℝ) ≤ p.2 := by exact_mod_cast hv
      have hvd' : (p.2:ℝ) ≤ 2*(p.1:ℝ) := by exact_mod_cast hvd
      have hdv' : (p.1:ℝ) ≤ (p.2:ℝ)^2 := by exact_mod_cast hdv
      have hlog : Real.log (p.2:ℝ) ≤ Real.log (A*(p.1:ℝ)) :=
        Real.log_le_log (by positivity) (hvd'.trans (by nlinarith))
      have hec := edge_cost hd (by positivity : 0 ≤ (p.2:ℝ)) hdv' hdD hA
      have hbudget' := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ (p.2:ℝ) by positivity)
      have hcost := mul_le_mul_of_nonneg_left hec (show 0 ≤ 2 + 2*A by linarith)
      have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*(p.1:ℝ) by positivity)
      have hv2 := mul_le_mul_of_nonneg_right hv' (mul_nonneg he hL)
      let b := A*(p.1:ℝ)*Real.log (A*(p.1:ℝ)) - (1+e)*(p.2:ℝ)*L/2
      calc
        ∑ g ∈ G p, (m g)^2 ≤ ∑ _g ∈ G p, Real.exp (2*b) :=
          Finset.sum_le_sum fun g hg => square_exp (hmom p hp g hg)
        _ = ((G p).card:ℝ) * Real.exp (2*b) := by simp
        _ ≤ Real.exp ((p.2:ℝ)*L + 2*(p.1:ℝ)*Real.log (p.2:ℝ)) * Real.exp (2*b) :=
          mul_le_mul_of_nonneg_right (hcount p hp) (Real.exp_pos _).le
        _ ≤ Real.exp (-e*L) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          dsimp [b]
          linarith only [hbudget',hcost,hlog',hv2]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne, (Real.exp_pos _).le]
  calc
    mass D G m ≤ ∑ _p ∈ cells D, Real.exp (-e*L) := Finset.sum_le_sum each
    _ = _ := by simp [cells_card]

/-- The section-five sum tends to zero throughout the stated degree range.
The carrier of graphs can vary with n. The only additional inputs are the
local edge/vertex restrictions, cell cardinalities, and individual moments. -/
theorem summed_mass_tends_zero {α : ℕ → Type*} (D : ℕ → ℕ)
    (G : (n : ℕ) → ℕ × ℕ → Finset (α n)) (m : (n : ℕ) → α n → ℝ)
    {A e : ℝ} (hA : 2 ≤ A) (he : 0 < e) (hD : admissible D)
    (hshape : ∀ᶠ n in atTop, ∀ p ∈ cells (D n), (G n p).Nonempty →
      2 ≤ p.2 ∧ p.2 ≤ 2*p.1 ∧ p.1 ≤ p.2^2)
    (hcount : ∀ᶠ n in atTop, ∀ p ∈ cells (D n), ((G n p).card : ℝ) ≤
      Real.exp ((p.2:ℝ)*logSize n + 2*(p.1:ℝ)*Real.log (p.2:ℝ)))
    (hmom : ∀ᶠ n in atTop, ∀ p ∈ cells (D n), ∀ g ∈ G n p, |m n g| ≤
      Real.exp (A*(p.1:ℝ)*Real.log (A*(p.1:ℝ)) - (1+e)*(p.2:ℝ)*logSize n/2)) :
    Tendsto (fun n => mass (D n) (G n) (m n)) atTop (𝓝 0) := by
  have hK : 0 < 2+2*A := by linarith
  have hδ : 0 < e / (2*(2+2*A)) := by positivity
  have hh := (entropy_littleO hD (show 1 ≤ A by linarith)).bound hδ
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold mass; positivity) _
    (degree_prefactor_tends_zero hD he)
  filter_upwards [hh, hshape, hcount, hmom, logSize_top.eventually_ge_atTop 1] with
    n hn hs hc hm hL
  have hlog : 0 ≤ Real.log (A*max 1 (D n : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog),
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ logSize n by linarith)] at hn
  apply mass_bound (D n) (G n) (m n) hA he.le (by linarith) _ hs hc hm
  calc
    _ ≤ (2+2*A) * ((e/(2*(2+2*A))) * logSize n) :=
      mul_le_mul_of_nonneg_left hn hK.le
    _ = e * logSize n/2 := by field_simp

end PlantedColoring.DegreeBound
