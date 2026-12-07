import CliqueSearch.Gate
import Mathlib.Algebra.Order.Floor.Ring

namespace CliqueSearch
open Finset
open scoped BigOperators
noncomputable section

/-- Summing the early blocks costs at most T plus one step of size r. -/
theorem budget_early_length (B : ℕ) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) :
    ∑ i ∈ range B, (if (i:ℝ)*r ≤ T then r else 0) ≤ T+r := by
  classical
  rw [← sum_filter]
  let J := (range B).filter fun i : ℕ => (i:ℝ)*r ≤ T
  have hsub : J ⊆ range (⌊T/r⌋₊+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hr).mpr (mem_filter.mp hi).2)))
  have hcount : J.card ≤ ⌊T/r⌋₊+1 := (card_le_card hsub).trans_eq (card_range _)
  have hcount' : (J.card:ℝ) ≤ (⌊T/r⌋₊:ℝ)+1 := by exact_mod_cast hcount
  rw [sum_const,nsmul_eq_mul]
  change (J.card:ℝ)*r ≤ _
  have hf := (Nat.floor_le (show 0 ≤ T/r from div_nonneg hT hr.le))
  have hx := (le_div_iff₀ hr).mp hf
  linarith [mul_le_mul_of_nonneg_right hcount' hr.le]

/-- A shift lets us telescope the late-block weight from 1/(1+T). -/
theorem budget_late_tail (B : ℕ) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ j ∈ range B, (if T < (j:ℝ)*r then r/(1+(j:ℝ)*r)^2 else 0) ≤ 8/(1+T) := by
  let g (j : ℕ) := 1/(1+T+(j:ℝ)*r)
  have step (j : ℕ) : (if T < (j:ℝ)*r then r/(1+(j:ℝ)*r)^2 else 0) ≤
      8*(g j-g (j+1)) := by
    let u := 1+T+(j:ℝ)*r
    let v := 1+(j:ℝ)*r
    have hu : 1 ≤ u := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hr]
    have hp : 0 < u := by linarith
    have hv : 0 < v := by dsimp [v]; positivity
    have hrp : 0 < u+r := by linarith
    have eqg : g (j+1) = 1/(u+r) := by dsimp [g,u]; push_cast; ring
    rw [eqg]
    change (if T < (j:ℝ)*r then r/v^2 else 0) ≤ 8*(1/u-1/(u+r))
    have hdiff : 1/u-1/(u+r) = r/(u*(u+r)) := by field_simp; ring
    rw [hdiff]
    split_ifs with h
    · have huv : u ≤ 2*v := by dsimp [u,v]; linarith
      have hprod : u*(u+r) ≤ 8*v^2 := by
        have h1 : u+r ≤ 2*u := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hp.le
        have h3 := pow_le_pow_left₀ hp.le huv 2
        nlinarith only [h2,h3]
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ (sq_pos_of_pos hv) (mul_pos hp hrp)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hprod hr])
    · positivity
  have hh := sum_le_sum (s:=range B) fun j _ => step j
  rw [← mul_sum, sum_range_sub'] at hh
  apply hh.trans
  have hB : 0 ≤ g B := by dsimp [g]; positivity
  have h0 : g 0 = 1/(1+T) := by simp [g]
  rw [h0]
  simp only [div_eq_mul_inv,one_mul]
  linarith

/-- The expected number of selected vertices contributed by empty prefixes
is bounded by the geometric series, using the factorial-moment lower bound
for the probability of a nonempty block. -/
theorem budget_empty_sum (B : ℕ) {e r : ℝ} (he : 0 ≤ e) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hocc : r-r^2 ≤ 1-e) : r*∑ b : Fin B, e^b.val ≤ 1+2*r := by
  have ha : 0 < 1-e := by nlinarith [mul_pos hr (show 0 < 1-r by linarith)]
  have hgeo : (1-e)*(∑ b : Fin B, e^b.val) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => e^j)]
    have hg := geom_sum_mul e B
    nlinarith only [hg,pow_nonneg he B]
  have bound : r ≤ (1+2*r)*(1-e) := by
    have h := mul_le_mul_of_nonneg_left hocc (show 0 ≤ 1+2*r by linarith)
    nlinarith only [h,mul_nonneg (sq_nonneg r) (show 0 ≤ 1-2*r by linarith)]
  apply le_of_mul_le_mul_left (a := 1-e) _ ha
  nlinarith only [mul_le_mul_of_nonneg_left hgeo hr.le,bound]

end
end CliqueSearch
