import CliqueSearch.FourierTruncationVector
import CliqueSearch.FourierTruncationUnique

namespace CliqueSearch.FourierTruncation
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- Finite form of the fixed-confidence construction. Here a is the probability
that one specified s-set is a clique, and the list size M fixes the mean count. -/
theorem finite_construction {n s M : ℕ} (V : Finset (Fin n)) (hs : 0 < s) (ht : 0 < s.choose 2)
    (hsV : s ≤ V.card) (q Q : ℝ) (hq : 0 ≤ q) (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hbudget : 1 ≤ (1/2:ℝ)^(s.choose 2)*q^s)
    (hsmall : (s:ℝ)*s*Q ≤ (V.card:ℝ)/2) :
    let a := (1/2:ℝ)^(s.choose 2)
    let μ := (M:ℝ)*a
    let B := (M:ℝ)*(M-1)*(a^2*(q/Q)*2)
    ∃ f : Score n, HasDegree (cutoffDegree (s.choose 2) s) f ∧
      (∫ G, energy (f G) ∂law n) ≤ (16/9:ℝ)*s*(μ+B) ∧
      μ-μ^2-B-16*(s:ℝ)⁻¹^2*((s:ℝ)*(μ+B)) ≤ (law n).real (exactEvent f s) := by
  classical
  let a := (1/2:ℝ)^(s.choose 2)
  let B := (M:ℝ)*(M-1)*(a^2*(q/Q)*2)
  let D := cutoffDegree (s.choose 2) s
  obtain ⟨pick,hsizes,hpool⟩ := select_clique_family half V hs hsV q Q hq hQ hqQ hbudget hsmall M
  let j (i k : Fin M) := jointClique half (pick i) (pick k)
  let b (i k : Fin M) := if i=k then 0 else
    if 0 < (pick i ∩ pick k).card then j i k else 0
  have hsum : ∑ i, ∑ k, b i k ≤ B := hpool
  have hpos (i k : Fin M) : 0 ≤ j i k := measureReal_nonneg
  have self (i : Fin M) : j i i = a := by
    simp only [j,jointClique,Set.inter_self,contains_cliquePairs,measureReal_def,prob_fixed_clique,
      ENNReal.toReal_pow,ENNReal.coe_toReal,unitInterval.coe_toNNReal,hsizes,half,a]
  have hup (i k : Fin M) : (if i=k then 0 else j i k) ≤ a^2+b i k := by
    by_cases he : i = k
    · simp [b,he,sq_nonneg]
    by_cases hh : 0 < (pick i ∩ pick k).card
    · simp only [b,if_neg he,if_pos hh]; linarith [sq_nonneg a]
    · have h0 : (pick k ∩ pick i).card = 0 := by rw [Finset.inter_comm]; omega
      have hp := jointClique_le half (pick i) (pick k) (hsizes i) (hsizes k) hs q hq hbudget
      simp only [if_neg he,b,if_neg hh,add_zero]
      simpa only [h0,pow_zero,mul_one,half,a,j] using hp
  have hdiag (i k : Fin M) : ((pick i ∩ pick k).card : ℝ)*j i k ≤
      (if k=i then (s:ℝ)*a else 0) + (s:ℝ)*b i k := by
    by_cases he : i=k
    · subst k; simp [b,self,hsizes]
    by_cases hh : 0 < (pick i ∩ pick k).card
    · simp only [b,he,Ne.symm he,hh,if_false,if_true,zero_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card
        (Finset.inter_subset_left (s₁ := pick i) (s₂ := pick k))).trans_eq (hsizes i)) (hpos i k)
    · have hz : (pick i ∩ pick k).card = 0 := by omega
      simp only [if_neg he,if_neg (Ne.symm he),b,hz,lt_irrefl,if_false,Nat.cast_zero,zero_mul,mul_zero,zero_add,le_refl]
  have henergy : (∫ G, energy (coverCount pick G) ∂law n) ≤ (s:ℝ)*((M:ℝ)*a+B) := by
    rw [law,expected_coverCount_energy]
    calc
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hdiag i k
      _ = (M:ℝ)*((s:ℝ)*a) + (s:ℝ)*(∑ i, ∑ k, b i k) := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        simp [nsmul_eq_mul]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) s)]
  have hpair : (∑ i, ∑ k, if i=k then 0 else j i k) ≤ ((M:ℝ)*a)^2+B := by
    calc
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hup i k
      _ = (M:ℝ)*((M:ℝ)*a^2) + ∑ i, ∑ k, b i k := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hsum,show (M:ℝ)*((M:ℝ)*a^2)=((M:ℝ)*a)^2 by ring]
  have huniq : (M:ℝ)*a-((M:ℝ)*a)^2-B ≤ (law n).real {G | (successful pick G).card = 1} := by
    have h := unique_probability pick half
    have normite (i k : Fin M) : @ite ℝ (i=k) (Classical.propDecidable _) 0 (jointClique half (pick i) (pick k)) = (if i=k then 0 else j i k) := by by_cases e : i=k <;> simp only [e,if_false,if_true,j]
    simp only [normite] at h
    simp only [hsizes,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change (M:ℝ)*a-_ ≤ (law n).real _ at h
    linarith only [h,hpair]
  refine ⟨scores pick D,scores_degree pick D,?_,?_⟩
  · exact (scores_energy pick D).trans (by linarith only [henergy])
  · have he := (errorSum_bound pick ht hs (fun i => by rw [hsizes i])).trans
      (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))
    have hpr := exact_probability pick D s hsizes
    change _-16*(∫ G, errorSum pick D G ∂law n) ≤ _ at hpr
    change (∫ G, errorSum pick D G ∂law n) ≤ _ at he
    change (M:ℝ)*a-((M:ℝ)*a)^2-B-16*(s:ℝ)⁻¹^2*((s:ℝ)*((M:ℝ)*a+B)) ≤ _
    linarith only [huniq,he,hpr]

end
end CliqueSearch.FourierTruncation
