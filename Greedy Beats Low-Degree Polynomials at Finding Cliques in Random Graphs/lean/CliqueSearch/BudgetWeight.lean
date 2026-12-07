import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite estimates for the polynomial used on early blocks at norm factor close to one. -/
namespace CliqueSearch
open Finset
open scoped BigOperators

/-- The interpolation polynomial equals one at zero and vanishes at the
first d positive integers. -/
noncomputable def earlyWeight (d : ℕ) (z : ℝ) : ℝ :=
  ∏ j ∈ range d, (1-z/(j+1))

@[simp] theorem earlyWeight_zero (d : ℕ) : earlyWeight d 0 = 1 := by
  simp [earlyWeight]

theorem earlyWeight_nat_succ (d z : ℕ) :
    earlyWeight d (z+1 : ℕ) = (-1:ℝ)^d * z.choose d := by
  induction d with
  | zero => simp [earlyWeight]
  | succ d ih =>
    rw [earlyWeight, prod_range_succ, ← earlyWeight, ih, pow_succ]
    by_cases hz : d ≤ z
    · have hreal : (z.choose (d+1):ℝ) * (d+1) = (z.choose d:ℝ) * ((z:ℝ)-d) := by
        have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq z d)
        simpa [Nat.cast_sub hz] using h
      push_cast
      have hn : (d:ℝ)+1 ≠ 0 := by positivity
      field_simp [hn]
      first | linear_combination ((-1:ℝ)^d) * hreal | linear_combination (-(-1:ℝ)^d) * hreal | linear_combination hreal
    · have hlt : z < d := by omega
      simp [Nat.choose_eq_zero_of_lt hlt,Nat.choose_eq_zero_of_lt (by omega : z < d+1)]

/-- Count two d-subsets by the size of their union. For a given j-element
union, each point has at most four membership patterns in the ordered pair. -/
theorem choose_sq_le_union_count (z d : ℕ) :
    z.choose d ^ 2 ≤ ∑ j ∈ Icc d (2*d), 4^j * z.choose j := by
  classical
  let base := univ (α := Fin z)
  let pairs := (base.powersetCard d) ×ˢ (base.powersetCard d)
  let family := fun (j : ℕ) => (base.powersetCard j).biUnion fun U =>
    U.powerset ×ˢ U.powerset
  have cover : pairs ⊆ (Icc d (2*d)).biUnion family := by
    intro pair hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hA,hAc⟩ := mem_powersetCard.mp ha
    obtain ⟨hB,hBc⟩ := mem_powersetCard.mp hb
    let U := pair.1 ∪ pair.2
    have hsmall : d ≤ U.card := hAc ▸ card_le_card (subset_union_left (s₂ := pair.2))
    have hbig : U.card ≤ 2*d := (card_union_le ..).trans (by omega)
    refine mem_biUnion.mpr ⟨U.card,mem_Icc.mpr ⟨hsmall,hbig⟩,?_⟩
    refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨union_subset hA hB,rfl⟩,?_⟩
    exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
  have counts (j : ℕ) : (family j).card ≤ 4^j * z.choose j := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _U ∈ base.powersetCard j, 4^j := by
        apply sum_congr rfl
        intro U hu
        rw [card_product, card_powerset, (mem_powersetCard.mp hu).2, ← mul_pow]
        rfl
      _ = 4^j * z.choose j := by simp [base,mul_comm]
      _ ≤ _ := le_rfl
  calc
    z.choose d ^ 2 = pairs.card := by simp [pairs,base,pow_two]
    _ ≤ ((Icc d (2*d)).biUnion family).card := card_le_card cover
    _ ≤ ∑ j ∈ Icc d (2*d), (family j).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun j _ => counts j)

end CliqueSearch
