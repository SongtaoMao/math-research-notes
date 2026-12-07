import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

/-! Write a vector of positive rational proportions as positive integer
multiplicities divided by their sum. One rounded packet contains one copy
of each multiplicity. -/
noncomputable section
namespace CliqueSearch.Hypergraph
open Filter
open scoped Topology

def packetCount {r : ℕ} (a : Fin r → ℕ) (L ρ : ℝ) (n : ℕ) : ℕ :=
  ⌊ρ*(Real.log n / (L*∏ i,(a i:ℝ)))^((r:ℝ)⁻¹)⌋₊

def packetDenominator {r : ℕ} (a : Fin r → ℕ) (b : ℕ) := b + ∑ i,a i

def packetQuotas {r : ℕ} (a : Fin r → ℕ) (b t : ℕ) : Fin (r+1) → ℕ := Fin.cons (b*t) (fun i => a i*t)

theorem packetQuotas_sum {r : ℕ} (a : Fin r → ℕ) (b t : ℕ) :
    ∑ i, packetQuotas a b t i = packetDenominator a b*t := by
  simp [packetQuotas,packetDenominator,Fin.sum_univ_succ,add_mul,Finset.sum_mul]

theorem packet_sum_proportions {r : ℕ} (a : Fin r → ℕ) (b t : ℕ) (hd : 0 < packetDenominator a b)
    (i : Fin (r+1)) : (packetQuotas a b t i : ℝ) =
      (((Fin.cons b a : Fin (r+1) → ℕ) i : ℕ):ℝ)/packetDenominator a b * (packetDenominator a b*t:ℕ) := by
  have h := (Nat.cast_pos (α:=ℝ)).mpr hd
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [packetQuotas] <;> field_simp

/-- In the formula for the online threshold the largest proportion cancels.
Multiplication by the common denominator takes packets back to vertices. -/
theorem packet_online_formula {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (b : ℕ)
    (ha : ∀ i,0 < a i) (hb : 0 < b) (X L : ℝ) (hX : 0 ≤ X) (hL : 0 < L) :
    let d : ℝ := packetDenominator a b
    (((b:ℝ)/d*(X/L)) / (((b:ℝ)/d)*∏ i,(a i:ℝ)/d))^((r:ℝ)⁻¹) =
      d*(X/(L*∏ i,(a i:ℝ)))^((r:ℝ)⁻¹) := by
  let d : ℝ := packetDenominator a b
  have hd : 0 < d := by dsimp [d,packetDenominator]; positivity
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hA : 0 < ∏ i,(a i:ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast ha i
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  change _ = d*_
  have eq : (b/d*(X/L))/(b/d*∏ i,(a i:ℝ)/d) = d^r * (X/(L*∏ i,(a i:ℝ))) := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    field_simp
  rw [eq,Real.mul_rpow (pow_nonneg hd.le _) (div_nonneg hX (mul_pos hL hA).le),
    ← Real.rpow_natCast,← Real.rpow_mul hd.le,mul_inv_cancel₀ hr',Real.rpow_one]

theorem packetCount_estimates {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (ha : ∀ i,0 < a i)
    (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    let A := ∏ i,(a i:ℝ)
    let t := packetCount a L ρ
    Tendsto t atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      (ρ/2)^r/(L*A)*Real.log n ≤ (t n:ℝ)^r ∧
      (t n:ℝ)^r ≤ ρ^r/(L*A)*Real.log n := by
  let A := ∏ i,(a i:ℝ)
  have hA : 0 < A := Finset.prod_pos (fun i _ => by exact_mod_cast ha i)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let x := fun n : ℕ => (Real.log n/(L*A))^((r:ℝ)⁻¹)
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hr')).comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (mul_pos hL hA))
  have hx' : Tendsto (fun n => ρ*x n) atTop atTop := hx.const_mul_atTop hρ
  constructor
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [hx'.eventually_ge_atTop (m:ℝ)] with n hn
    exact (Nat.le_floor_iff (by exact (Nat.cast_nonneg m).trans hn)).mpr hn
  · filter_upwards [hx'.eventually_ge_atTop 2,eventually_ge_atTop 1] with n hn hn'
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
    have rpow : x n ^ r = Real.log n/(L*A) := by
      rw [show x n = _ from rfl,← Real.rpow_mul_natCast (div_nonneg hlog (mul_pos hL hA).le)]
      simp [hr'.ne']
    have lower : ρ/2*x n ≤ (packetCount a L ρ n:ℝ) := by
      have h := Nat.lt_floor_add_one (ρ*x n)
      change 2 ≤ ρ*x n at hn
      change ρ/2*x n ≤ ((⌊ρ*x n⌋₊:ℕ):ℝ)
      linarith
    have upper : (packetCount a L ρ n:ℝ) ≤ ρ*x n := Nat.floor_le (by linarith)
    have hx0 : 0 ≤ x n := Real.rpow_nonneg (div_nonneg hlog (mul_pos hL hA).le) _
    have lo := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ ρ/2) hx0) lower r
    have hi := pow_le_pow_left₀ (Nat.cast_nonneg _) upper r
    rw [mul_pow,rpow] at lo hi
    constructor
    · calc
        _ = (ρ/2)^r * (Real.log n/(L*A)) := by ring
        _ ≤ _ := lo
    · calc
        _ ≤ _ := hi
        _ = _ := by ring

/-- The integer score target is precisely the largest multiple of the common
denominator below the specified fraction of the online threshold. -/
theorem packet_total_is_rounded_online_size {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ)
    (b : ℕ) (ha : ∀ i,0 < a i) (hb : 0 < b) (q ρ : ℝ)
    (hq : 0 < q) (hq' : q < 1) (n : ℕ) (hn : 1 ≤ n) :
    let d := packetDenominator a b
    let γ := fun j => (a j:ℝ)/d
    let last : ℝ := b/d
    let online := (last*Real.logb (1/q) n/(last*∏ i,γ i))^((r:ℝ)⁻¹)
    d*packetCount a (-Real.log q) ρ n = d*⌊ρ*online/d⌋₊ := by
  let d := packetDenominator a b
  have hdN : 0 < d := by dsimp [d,packetDenominator]; omega
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast hdN.ne'
  have hL := neg_pos.mpr (Real.log_neg hq hq')
  have eq := packet_online_formula hr a b ha hb (Real.log n) (-Real.log q)
    (Real.log_nonneg (by exact_mod_cast hn)) hL
  dsimp only
  dsimp only at eq
  simp only [Real.logb,one_div,Real.log_inv]
  rw [eq]
  unfold packetCount
  congr 2
  change _ = ρ*((d:ℝ)*_)/(d:ℝ)
  field_simp

end CliqueSearch.Hypergraph
