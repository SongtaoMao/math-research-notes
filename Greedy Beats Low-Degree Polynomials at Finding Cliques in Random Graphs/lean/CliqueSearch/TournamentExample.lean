import CliqueSearch.SeededEstimatesBasic
import CliqueSearch.Overlap
import CliqueSearch.BlockLaw

/-! If a vertex score has zero influence from nonincident edges, any pair
of competing high-score events forces one endpoint to see a present edge.
The resulting orientation bounds the expected number of high scores. -/
noncomputable section
namespace CliqueSearch
open BiasedCube MeasureTheory Classical
open scoped BigOperators

private def forcedNeighbors {V : Type*} [Fintype V] (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (R i)

private theorem mem_forcedNeighbors {V : Type*} [Fintype V] (R : V → V → Prop) (i j : V) :
    j ∈ forcedNeighbors R i ↔ R i j := by simp [forcedNeighbors]

/-- Every nonempty induced tournament has a vertex with at least half the
other vertices as outgoing neighbors. The relation may orient a pair both
ways. -/
private theorem many_forced {V : Type*} [Fintype V] (R : V → V → Prop)
    (hR : ∀ i j,i ≠ j → R i j ∨ R j i) (B : Finset V) (hne : B.Nonempty) :
    ∃ i ∈ B, B.card-1 ≤ 2*(Finset.univ.filter (R i)).card := by
  classical
  let d := fun i => (Finset.univ.filter (R i)).card
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image B d hne
  refine ⟨v,hv,?_⟩
  let edge := fun i j => if R i j then 1 else 0
  have pair (i j : V) : (if i ≠ j then 1 else 0) ≤ edge i j + edge j i := by
    by_cases hij : i = j
    · simp [hij]
    · rcases hR i j hij with h | h <;> simp [edge,h,hij]
  have hr (i) (hi : i ∈ B) : (∑ j ∈ B, if i ≠ j then 1 else 0) = B.card-1 := by
    have hf : B.filter (fun j => i ≠ j) = B.erase i := by ext j;simp [and_comm,ne_comm]
    simp only [Finset.sum_boole,hf,Finset.card_erase_of_mem hi,Nat.cast_id]
  have hr' (i) : ∑ j ∈ B,edge i j ≤ d i := by
    simp [edge,Finset.sum_boole,d]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hcount : B.card*(B.card-1) ≤ B.card*(2*d v) := by
    calc
      _ = ∑ i ∈ B, ∑ j ∈ B,if i ≠ j then 1 else 0 := by
        rw [Finset.sum_congr rfl hr];simp
      _ ≤ ∑ i ∈ B,∑ j ∈ B,(edge i j + edge j i) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
      _ = 2*(∑ i ∈ B,∑ j ∈ B,edge i j) := by
        simp only [Finset.sum_add_distrib,two_mul]
        rw [Finset.sum_comm (s:=B) (t:=B) (f:=fun i j => edge j i)]
      _ ≤ 2*(∑ _i ∈ B,d v) := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi => (hr' i).trans (hmax i hi))
      _ = _ := by simp;ring
  exact Nat.le_of_mul_le_mul_left hcount (Finset.card_pos.mpr hne)

private theorem orientation_sum {V : Type*} [Fintype V] (R : V → V → Prop)
    (hR : ∀ i j,i ≠ j → R i j ∨ R j i) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    (∑ i,p^(forcedNeighbors R i).card) ≤ 1/(1-Real.sqrt p) := by
  classical
  unfold forcedNeighbors
  let z := Real.sqrt p
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z < 1 := by nlinarith [Real.sq_sqrt hp]
  have all (B : Finset V) : (∑ i ∈ B,p^(Finset.univ.filter (R i)).card) ≤
      ∑ t ∈ Finset.range B.card,z^t := by
    induction B using Finset.strongInductionOn
    rename_i B ih
    rcases B.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨i,hi,hdeg⟩ := many_forced R hR B hne
    have hrest := ih (B.erase i) (Finset.erase_ssubset hi)
    rw [Finset.card_erase_of_mem hi] at hrest
    have hpow : p^(Finset.univ.filter (R i)).card ≤ z^(B.card-1) := by
      calc
        _ = z^(2*(Finset.univ.filter (R i)).card) := by rw [pow_mul,Real.sq_sqrt hp]
        _ ≤ _ := pow_le_pow_of_le_one hz hz'.le hdeg
    have hb := Finset.card_pos.mpr hne
    rw [←Finset.sum_erase_add B _ hi]
    calc
      _ ≤ (∑ t ∈ Finset.range (B.card-1),z^t)+z^(B.card-1) := add_le_add hrest hpow
      _ = _ := by rw [←Finset.sum_range_succ,Nat.sub_add_cancel hb]
  apply (all Finset.univ).trans
  apply (le_div_iff₀ (sub_pos.mpr hz')).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hz (Finset.univ : Finset V).card]

private theorem local_of_zero {n : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (f : Graph n → Point n) (i : Fin n) (h0 : offCharge p f i = 0)
    (x y : Edge n → Bool) (same : ∀ e, i ∈ e.val → x e = y e) :
    f (graphOfBits x) i = f (graphOfBits y) i := by
  let v := fun x => f (graphOfBits x) i
  let B := incidentEdges i
  have hr := residual_variance_le hp hp' B v
  change mean (p:ℝ) (fun x => (v x - revealed p B v x)^2) ≤ offCharge p f i at hr
  rw [h0] at hr
  have he (x : Edge n → Bool) : v x = revealed p B v x := by
    have hwt (y : Edge n → Bool) : 0 < atom (p:ℝ) y := Finset.prod_pos fun e _ => by
      unfold weight
      split_ifs <;> linarith
    have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun y => atom (p:ℝ) y*(v y-revealed p B v y)^2)
      (fun y _ => mul_nonneg (hwt y).le (sq_nonneg _)) (Finset.mem_univ x)
    have hc := h.trans hr
    have hz : (v x-revealed p B v x)^2 ≤ 0 := nonpos_of_mul_nonpos_right hc (hwt x)
    nlinarith [sq_nonneg (v x-revealed p B v x)]
  have hR : revealed (p:ℝ) B v x = revealed p B v y := by
    unfold revealed
    apply congrArg (mean (p:ℝ))
    funext w
    apply congrArg v
    funext e
    by_cases h : e ∈ B
    · simp [retain,h,same e (Finset.mem_filter.mp h).2]
    · simp [retain,h]
  exact (he x).trans (hR.trans (he y).symm)


/-- Fixed-seed form of the zero off-influence example. -/
theorem zero_off_influence_example {n m : ℕ} (p : unitInterval) (hp : 0 < (p:ℝ))
    (hp' : (p:ℝ) < 1) (b : ℝ) (hb : 1/2 < b) (f : Graph n → Point n)
    (hull : ∀ G,f G ∈ cappedHull G m) (h0 : ∑ i,offCharge p f i = 0) :
    (∑ i,scoreMass p b f i) ≤ 1/(1-Real.sqrt (p:ℝ)) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have zero (i) : offCharge p f i = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => offCharge_nonneg' p.2.1 p.2.2 f i)).mp h0 i (Finset.mem_univ _)
  let R := fun i j => i ≠ j ∧ ∀ G : Graph n, b ≤ f G i → G.Adj i j
  have orient (i j) (hij : i ≠ j) : R i j ∨ R j i := by
    by_contra hboth
    have hn₁ : ¬∀ G : Graph n,b ≤ f G i → G.Adj i j := fun h => hboth (.inl ⟨hij,h⟩)
    have hn₂ : ¬∀ G : Graph n,b ≤ f G j → G.Adj j i := fun h => hboth (.inr ⟨hij.symm,h⟩)
    push Not at hn₁ hn₂
    obtain ⟨G,hG,heG⟩ := hn₁
    obtain ⟨H,hH,heH⟩ := hn₂
    let e := edgeBetween i j hij
    have h0G : graphBits G e = false := Bool.eq_false_iff.mpr (fun h => heG ((graphBits_true G e).mp h))
    have h0H : graphBits H e = false := Bool.eq_false_iff.mpr (fun h => heH (((graphBits_true H e).mp h : H.Adj i j).symm))
    let x := fun d : Edge n => if i ∈ d.val then graphBits G d else graphBits H d
    have hsameG := local_of_zero p hp hp' f i (zero i) x (graphBits G)
      (fun d hd => if_pos hd)
    have hsameH := local_of_zero p hp hp' f j (zero j) x (graphBits H) (fun d hd => by
      by_cases hi : i ∈ d.val
      · have hde : d = e := Subtype.ext ((Sym2.mem_and_mem_iff hij).mp ⟨hi,hd⟩)
        subst d
        simp only [x,if_pos hi,h0G,h0H]
      · exact if_neg hi)
    rw [show graphOfBits (graphBits G) = G from (graphCubeEquiv n).left_inv G] at hsameG
    rw [show graphOfBits (graphBits H) = H from (graphCubeEquiv n).left_inv H] at hsameH
    have hn : ¬ (graphOfBits x).Adj i j := by
      change ¬ e.val ∈ (graphOfBits x).edgeSet
      rw [mem_graphOfBits]
      have hi : i ∈ e.val := Sym2.mem_mk_left i j
      simp [x,hi,h0G]
    linarith [hull_nonedge (hull (graphOfBits x)) hij hn]
  have mass (i : Fin n) : scoreMass p b f i ≤ (p:ℝ)^(forcedNeighbors R i).card := by
    let S := (forcedNeighbors R i).map (Sym2.mkEmbedding i)
    let A := {G : Graph n | b ≤ f G i}
    have hA : μ.real A = scoreMass p b f i := by
      rw [←integral_indicator_one (μ:=μ) (s:=A) (Set.toFinite _).measurableSet,integral_eq_cube_mean]
      rfl
    have hsub : A ⊆ containsEdges S := by
      intro G hG e he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
      exact ((mem_forcedNeighbors R i j).mp hj).2 G hG
    have hnd (e) (he : e ∈ S) : ¬e.IsDiag := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
      exact Sym2.mk_isDiag_iff.not.mpr ((mem_forcedNeighbors R i j).mp hj).1
    rw [←hA]
    apply (measureReal_mono (μ:=μ) hsub).trans_eq
    rw [measureReal_def,prob_containsEdges p S hnd,ENNReal.toReal_pow]
    simp [S]
  exact (Finset.sum_le_sum (fun i _ => mass i)).trans (orientation_sum R orient p p.2.1 hp')

/-- Averaging the exact constant over independent seeds. -/
theorem seeded_zero_off_influence_example {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (p : unitInterval) (hp : 0 < (p:ℝ))
    (hp' : (p:ℝ) < 1) (b : ℝ) (hb : 1/2 < b) (g : Graph n → Ω → Point n)
    (hm : ∀ G,Measurable (g G)) (hg : ∀ᵐ x ∂jointLaw n p ν,g x.1 x.2 ∈ cappedHull x.1 m)
    (h0 : (∫ w,∑ i,offCharge p (fun G => g G w) i ∂ν) = 0) :
    (∫ w,∫ G,((above b (g G w)).card:ℝ) ∂SimpleGraph.binomialRandom (Fin n) p ∂ν) ≤
      1/(1-Real.sqrt (p:ℝ)) := by
  let v := feasibleSeedScore (m:=m) g
  have hv (G) := measurable_feasibleSeedScore (m:=m) g G (hm G)
  have hf (G) (w) := feasibleSeedScore_mem (m:=m) g G w
  have hae := feasibleSeedScore_ae ν p hp hp' g hg
  let J := fun w => ∑ i,offCharge p (fun G => v G w) i
  have hJ : (∫ w,J w ∂ν) = 0 :=
    (integral_congr_ae (hae.mono fun w he => congrArg (fun f => ∑ i,offCharge p f i) he)).trans h0
  have hn (w) : 0 ≤ J w := Finset.sum_nonneg fun i _ => offCharge_nonneg' p.2.1 p.2.2 _ i
  have hZ := (integral_eq_zero_iff_of_nonneg hn (integrable_seed_offInfluence ν p v hf hv)).mp hJ
  simp_rw [integral_above_eq_mass]
  calc
    _ = ∫ w,∑ i,scoreMass p b (fun G => v G w) i ∂ν :=
      integral_congr_ae (hae.mono fun w he => congrArg (fun f => ∑ i,scoreMass p b f i) he.symm)
    _ ≤ ∫ _w,1/(1-Real.sqrt (p:ℝ)) ∂ν := by
      apply integral_mono_ae (integrable_seed_scoreMass ν p b v hv) (integrable_const _)
      filter_upwards [hZ] with w hw
      exact zero_off_influence_example p hp hp' b hb _ (fun G => hf G w) hw
    _ = _ := by simp

end CliqueSearch
