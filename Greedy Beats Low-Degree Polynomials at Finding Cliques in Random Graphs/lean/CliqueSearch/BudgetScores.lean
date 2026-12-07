import CliqueSearch.BudgetWeight
import CliqueSearch.Gate

/-! Block scores with a polynomial vanishing on the first d positive counts. -/
noncomputable section
namespace CliqueSearch
open MvPolynomial
open scoped BigOperators

def budgetWeight (d : ℕ) (T μ z : ℝ) := if μ ≤ T then earlyWeight d z else blockWeight (1+μ) z

def budgetWeightPoly {E : Type*} (d : ℕ) (T μ : ℝ) (P : MvPolynomial E ℝ) :=
  if μ ≤ T then ∏ j ∈ Finset.range d, (1-C ((j:ℝ)+1)⁻¹*P) else weightPoly P μ

theorem eval_budgetWeight {E : Type*} (x : E → ℝ) (d : ℕ) (T μ : ℝ) (P : MvPolynomial E ℝ) :
    eval x (budgetWeightPoly d T μ P) = budgetWeight d T μ (eval x P) := by
  unfold budgetWeightPoly budgetWeight
  split_ifs
  · simp [earlyWeight,div_eq_inv_mul]
  · exact eval_weightPoly x P μ

theorem budgetWeight_zero (d : ℕ) (T μ : ℝ) : budgetWeight d T μ 0 = 1 := by
  unfold budgetWeight; split_ifs <;> simp [blockWeight]

theorem budgetWeight_nonpos {d : ℕ} (hd : Odd d) (T μ : ℝ) (z : ℕ) (hz : 0 < z) :
    budgetWeight d T μ z ≤ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  unfold budgetWeight
  split_ifs
  · rw [earlyWeight_nat_succ,hd.neg_one_pow]
    simp
  · exact mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]) (by positivity)

theorem budgetWeight_degree {E : Type*} (d h : ℕ) (T μ : ℝ) (P : MvPolynomial E ℝ)
    (hP : P.totalDegree ≤ h) : (budgetWeightPoly d T μ P).totalDegree ≤ max d 5*h := by
  unfold budgetWeightPoly
  split_ifs
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range d, h := by
        apply Finset.sum_le_sum
        intro j _
        apply (totalDegree_sub _ _).trans
        apply max_le (by simp)
        exact (totalDegree_mul _ _).trans (by simpa using hP)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right h (Nat.le_max_left d 5)
  · exact (weightPoly_degree P μ hP).trans (Nat.mul_le_mul_right h (Nat.le_max_right d 5))

open Classical in
def budgetScore {n B : ℕ} (d : ℕ) (T r : ℝ) (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) : Score n := fun G v =>
  let b := owner v
  eval (edgeValue G) (countPoly ((A b).filter (v ∈ ·)) *
    budgetWeightPoly d T (b.val*r) (prefixPoly A b))

theorem budgetScore_degree {n B s : ℕ} (d : ℕ) (T r : ℝ) (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (h : ∀ b S, S ∈ A b → S.card = s) :
    HasDegree ((max d 5+1)*s.choose 2) (budgetScore d T r A owner) := by
  classical
  intro v
  let b := owner v
  have hp : (prefixPoly A b).totalDegree ≤ s.choose 2 := totalDegree_finsetSum_le fun j _ => countPoly_degree (h j)
  have hu := countPoly_degree (A := (A b).filter (v ∈ ·)) (s := s) fun S hS => h b S (Finset.mem_filter.mp hS).1
  have hw := budgetWeight_degree d (s.choose 2) T (b.val*r) _ hp
  refine ⟨_,(totalDegree_mul _ _).trans ?_,fun _ => rfl⟩
  dsimp only [b] at hu hw
  rw [Nat.add_mul]; omega

private theorem budgetScore_value {n B : ℕ} (d : ℕ) (T r : ℝ) (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (G : Graph n) (v : Fin n) :
    budgetScore d T r A owner G v =
      (((counted G (A (owner v))).filter (v ∈ ·)).card:ℝ) * budgetWeight d T ((owner v).val*r)
        (∑ j ∈ Finset.univ.filter (· < owner v), ((counted G (A j)).card:ℝ)) := by
  classical
  simp [budgetScore,eval_budgetWeight,eval_countPoly,prefixPoly,counted,Finset.filter_filter,and_comm]

theorem budgetScore_success {n B s d : ℕ} (hd : Odd d) (T r : ℝ) (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (G : Graph n) (b : Fin B) (S : Finset (Fin n))
    (hs : s ≤ S.card) (hblocks : ∀ j R, R ∈ A j → ∀ v ∈ R, owner v = j)
    (hbefore : ∀ j < b, counted G (A j) = ∅) (hone : counted G (A b) = {S}) :
    success G (budgetScore d T r A owner G) s 0 := by
  classical
  have hmem : S ∈ counted G (A b) := by simp [hone]
  apply success_of_clique_scores (Finset.mem_filter.mp hmem).2 hs
  · intro v hv
    have ho := hblocks b S (Finset.mem_filter.mp hmem).1 v hv
    have hz : ∑ j ∈ Finset.univ.filter (· < b), ((counted G (A j)).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hbefore j (Finset.mem_filter.mp hj).2]
    simp [budgetScore_value,ho,hone,Finset.filter_singleton,hv,hz,budgetWeight_zero]
  · intro v hv
    rw [budgetScore_value]
    rcases lt_trichotomy (owner v) b with h|h|h
    · simp [hbefore _ h]
    · simp [h,hone,Finset.filter_singleton,hv]
    · let P := Finset.univ.filter (· < owner v)
      have hb : b ∈ P := by simp [P,h]
      have hl := Finset.single_le_sum (f := fun j => (counted G (A j)).card) (fun _ _ => Nat.zero_le _) hb
      have hp : 0 < ∑ j ∈ P, (counted G (A j)).card := by simpa only [hone,Finset.card_singleton,Nat.lt_iff_add_one_le,zero_add] using hl
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by
        simpa only [Nat.cast_sum] using budgetWeight_nonpos hd T ((owner v).val*r) _ hp)

theorem budgetScore_energy {n B s : ℕ} (d : ℕ) (T r : ℝ) (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (G : Graph n) (hs : ∀ b S, S ∈ A b → S.card = s) :
    energy (budgetScore d T r A owner G) ≤ s*∑ b : Fin B, ((counted G (A b)).card:ℝ)^2 *
      (budgetWeight d T (b.val*r) (∑ j ∈ Finset.univ.filter (· < b), ((counted G (A j)).card:ℝ)))^2 := by
  classical
  let W := fun b : Fin B => budgetWeight d T (b.val*r) (∑ j ∈ Finset.univ.filter (· < b), ((counted G (A j)).card:ℝ))
  let U := fun b (v : Fin n) => (((counted G (A b)).filter (v ∈ ·)).card : ℝ)
  have hscore (v) : budgetScore d T r A owner G v = U (owner v) v * W (owner v) := budgetScore_value .. 
  have hu (b) : ∑ v : Fin n, (U b v)^2 ≤ s*((counted G (A b)).card : ℝ)^2 :=
    vertex_count_energy _ (fun S h => hs b S (Finset.mem_filter.mp h).1)
  calc
    _ = ∑ v : Fin n, (U (owner v) v)^2*(W (owner v))^2 := by simp [energy,hscore,mul_pow]
    _ ≤ ∑ v : Fin n, ∑ b : Fin B, (U b v)^2*(W b)^2 := Finset.sum_le_sum fun v _ =>
      Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => mul_nonneg (sq_nonneg (U b v)) (sq_nonneg (W b))) (Finset.mem_univ (owner v))
    _ = ∑ b : Fin B, (∑ v : Fin n, (U b v)^2)*(W b)^2 := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ b : Fin B, (s*((counted G (A b)).card : ℝ)^2)*(W b)^2 :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hu b) (sq_nonneg _))
    _ = _ := by simp [W,Finset.mul_sum,mul_assoc]

end CliqueSearch
