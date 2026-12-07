import CliqueSearch.Model
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The deterministic score used in the block construction in Section 3. -/

namespace CliqueSearch

open scoped BigOperators
open MvPolynomial MeasureTheory

noncomputable section
open Classical in
/-- All potential edges on a candidate set, lifted to the ambient graph. -/
def ambientEdge {n : ℕ} (S : Finset (Fin n)) (e : {z : Sym2 S // ¬z.IsDiag}) : Edge n :=
  ⟨e.1.map Subtype.val, fun h => e.2 ((Sym2.isDiag_map Subtype.val_injective).1 h)⟩

open Classical in
def cliqueMonomial {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Edge n) ℝ :=
  ∏ e : {z : Sym2 S // ¬z.IsDiag}, X (ambientEdge S e)

theorem cliqueMonomial_degree {n : ℕ} (S : Finset (Fin n)) :
    (cliqueMonomial S).totalDegree ≤ S.card.choose 2 := by
  classical
  apply (totalDegree_finsetProd Finset.univ _).trans
  simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [Sym2.card_subtype_not_diag, Fintype.card_coe]

private theorem clique_iff_edges {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :
    G.IsClique (S : Set (Fin n)) ↔ ∀ e, (ambientEdge S e).1 ∈ G.edgeSet := by
  constructor
  · intro h e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact h a.property b.property (fun hab => he (Sym2.mk_isDiag_iff.mpr (Subtype.ext hab)))
  · intro h i hi j hj hij
    let a : S := ⟨i, hi⟩
    let b : S := ⟨j, hj⟩
    have hab : a ≠ b := fun he => hij (congrArg Subtype.val he)
    exact h ⟨Sym2.mk a b, fun hd => hab (Sym2.mk_isDiag_iff.mp hd)⟩

open Classical in
theorem eval_cliqueMonomial {n : ℕ} (G : Graph n) (S : Finset (Fin n)) :
    eval (edgeValue G) (cliqueMonomial S) = if G.IsClique (S : Set (Fin n)) then 1 else 0 := by
  classical
  simp only [cliqueMonomial, map_prod, eval_X]
  by_cases h : G.IsClique (S : Set (Fin n))
  · simp [h, edgeValue, (clique_iff_edges G S).1 h]
  · simp only [if_neg h]
    have hn := mt (clique_iff_edges G S).2 h
    push Not at hn
    obtain ⟨e, he⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [edgeValue, he])

/-- The number of retained cliques, as a polynomial before evaluation. -/
def countPoly {n : ℕ} (A : Finset (Finset (Fin n))) : MvPolynomial (Edge n) ℝ :=
  ∑ S ∈ A, cliqueMonomial S

open Classical in
def counted {n : ℕ} (G : Graph n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter (fun S => G.IsClique (S : Set (Fin n)))

theorem eval_countPoly {n : ℕ} (G : Graph n) (A : Finset (Finset (Fin n))) :
    eval (edgeValue G) (countPoly A) = ((counted G A).card : ℝ) := by
  classical
  simp [countPoly, map_sum, eval_cliqueMonomial, counted, Finset.sum_boole]

theorem countPoly_degree {n s : ℕ} {A : Finset (Finset (Fin n))}
    (h : ∀ S ∈ A, S.card = s) :
    (countPoly A).totalDegree ≤ s.choose 2 := by
  apply totalDegree_finsetSum_le
  intro S hS
  simpa [h S hS] using cliqueMonomial_degree S

/-- The polynomial weight of a block with preceding count T and prescribed mean μ. -/
def weightPoly {E : Type*} (T : MvPolynomial E ℝ) (μ : ℝ) : MvPolynomial E ℝ :=
  (1-T) * (1-C (1+μ)⁻¹ * T)^4

theorem weightPoly_degree {E : Type*} (T : MvPolynomial E ℝ) (μ : ℝ) {h : ℕ}
    (hT : T.totalDegree ≤ h) : (weightPoly T μ).totalDegree ≤ 5*h := by
  have A : (1 - T).totalDegree ≤ h := (totalDegree_sub _ _).trans (max_le (by simp) hT)
  have B : (C (1+μ)⁻¹ * T).totalDegree ≤ h := by
    simpa using (totalDegree_mul (C (1+μ)⁻¹) T).trans (by simpa using hT)
  have D : (1 - C (1+μ)⁻¹ * T).totalDegree ≤ h :=
    (totalDegree_sub _ _).trans (max_le (by simp) B)
  have H := totalDegree_pow (1 - C (1+μ)⁻¹ * T) 4
  have F := totalDegree_mul (1-T) ((1-C (1+μ)⁻¹*T)^4)
  unfold weightPoly
  omega

theorem eval_weightPoly_zero {E : Type*} (x : E → ℝ) (T : MvPolynomial E ℝ) (μ : ℝ)
    (h : eval x T = 0) : eval x (weightPoly T μ) = 1 := by simp [weightPoly, h]

theorem eval_weightPoly_nonpos {E : Type*} (x : E → ℝ) (T : MvPolynomial E ℝ) (μ : ℝ)
    (h : 1 ≤ eval x T) : eval x (weightPoly T μ) ≤ 0 := by
  simp only [weightPoly, map_mul, map_sub, map_pow, map_one, eval_C]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)

open Classical in
def prefixPoly {n B : ℕ} (A : Fin B → Finset (Finset (Fin n))) (b : Fin B) :
    MvPolynomial (Edge n) ℝ := ∑ j ∈ Finset.univ.filter (· < b), countPoly (A j)

open Classical in
/-- Each vertex takes the weight of its unique block, times its candidate count. -/
def scorePoly {n B : ℕ} (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (v : Fin n) : MvPolynomial (Edge n) ℝ :=
  let b := owner v
  countPoly ((A b).filter (v ∈ ·)) * weightPoly (prefixPoly A b) (b.val * rate)

theorem scorePoly_degree {n B s : ℕ} (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (h : ∀ b S, S ∈ A b → S.card = s) (v : Fin n) :
    (scorePoly A owner rate v).totalDegree ≤ 6*s.choose 2 := by
  classical
  have hp : (prefixPoly A (owner v)).totalDegree ≤ s.choose 2 :=
    totalDegree_finsetSum_le (fun j _ => countPoly_degree (h j))
  have hu : (countPoly ((A (owner v)).filter (v ∈ ·))).totalDegree ≤ s.choose 2 :=
    countPoly_degree (fun S hS => h _ _ (Finset.mem_filter.mp hS).1)
  have hw := weightPoly_degree _ ((owner v).val * rate) hp
  unfold scorePoly
  exact (totalDegree_mul _ _).trans (by omega)

/-- The score vector determined by a fixed choice of retained sets. -/
def blockScore {n B : ℕ} (A : Fin B → Finset (Finset (Fin n))) (owner : Fin n → Fin B)
    (rate : ℝ) (G : Graph n) (v : Fin n) : ℝ :=
  eval (edgeValue G) (scorePoly A owner rate v)

theorem blockScore_hasDegree {n B s : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (rate : ℝ) (h : ∀ b S, S ∈ A b → S.card = s) :
    HasDegree (6*s.choose 2) (blockScore A owner rate) :=
  fun v => ⟨_, scorePoly_degree A owner rate h v, fun _ => rfl⟩

private theorem counted_filter_vertex {n : ℕ} (G : Graph n) (A : Finset (Finset (Fin n)))
    (v : Fin n) :
    counted G (A.filter (v ∈ ·)) = (counted G A).filter (v ∈ ·) := by
  classical
  ext S
  simp [counted, and_right_comm]

open Classical in
/-- On the event that the first occupied block has a unique retained clique, the
    polynomial selects that clique and gives every other vertex a nonpositive score. -/
theorem blockScore_selects {n B : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (rate : ℝ) (G : Graph n) (b : Fin B) (S : Finset (Fin n))
    (hblocks : ∀ j T, T ∈ A j → ∀ v ∈ T, owner v = j)
    (hbefore : ∀ j < b, counted G (A j) = ∅)
    (hone : counted G (A b) = {S}) :
    (∀ v ∈ S, blockScore A owner rate G v = 1) ∧
    (∀ v ∉ S, blockScore A owner rate G v ≤ 0) := by
  classical
  have hmem : S ∈ counted G (A b) := by simp [hone]
  have retained := (Finset.mem_filter.mp hmem).1
  have prefixZero (c : Fin B) (hc : c ≤ b) :
      eval (edgeValue G) (prefixPoly A c) = 0 := by
    simp only [prefixPoly, map_sum, eval_countPoly]
    apply Finset.sum_eq_zero
    intro j hj
    have hjb := lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hc
    simp [hbefore _ hjb]
  have prefixPos (c : Fin B) (hc : b < c) :
      1 ≤ eval (edgeValue G) (prefixPoly A c) := by
    simp only [prefixPoly, map_sum, eval_countPoly]
    have hbmem : b ∈ Finset.univ.filter (· < c) := by simp [hc]
    have hsum := Finset.single_le_sum (f := fun j => ((counted G (A j)).card : ℝ))
      (fun j _ => Nat.cast_nonneg _) hbmem
    simpa [hone] using hsum
  constructor
  · intro v hv
    have ho := hblocks b S retained v hv
    simp [blockScore, scorePoly, ho, eval_countPoly, counted_filter_vertex, hone, Finset.filter_singleton, hv,
      eval_weightPoly_zero _ _ _ (prefixZero b le_rfl)]
  · intro v hv
    rcases lt_trichotomy (owner v) b with h | h | h
    · simp [blockScore, scorePoly, eval_countPoly, counted_filter_vertex, hbefore _ h]
    · simp [blockScore, scorePoly, h, eval_countPoly, counted_filter_vertex, hone, Finset.filter_singleton, hv]
    · change eval (edgeValue G) (_ * _) ≤ 0
      rw [map_mul, eval_countPoly]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (eval_weightPoly_nonpos _ _ _ (prefixPos _ h))

theorem blockScore_success {n B s : ℕ} (A : Fin B → Finset (Finset (Fin n)))
    (owner : Fin n → Fin B) (rate : ℝ) (G : Graph n) (b : Fin B) (S : Finset (Fin n))
    (hs : s ≤ S.card) (hblocks : ∀ j T, T ∈ A j → ∀ v ∈ T, owner v = j)
    (hbefore : ∀ j < b, counted G (A j) = ∅)
    (hone : counted G (A b) = {S}) :
    success G (blockScore A owner rate G) s 0 := by
  classical
  have hS : S ∈ counted G (A b) := by simp [hone]
  obtain ⟨hin, hout⟩ := blockScore_selects A owner rate G b S hblocks hbefore hone
  exact success_of_clique_scores (Finset.mem_filter.mp hS).2 hs hin hout

/-- Double counting vertex memberships bounds the squared coordinate counts in one block. -/
theorem vertex_count_energy {n s : ℕ} (A : Finset (Finset (Fin n)))
    (hs : ∀ S ∈ A, S.card = s) :
    ∑ i : Fin n, (((A.filter (i ∈ ·)).card : ℝ)^2) ≤ (s : ℝ) * (A.card : ℝ)^2 := by
  classical
  have hsum : (∑ i : Fin n, (A.filter (i ∈ ·)).card) = A.card*s := by
    calc
      _ = ∑ i : Fin n, ∑ S ∈ A, (if i ∈ S then 1 else 0 : ℕ) := by simp [Finset.sum_boole]
      _ = ∑ S ∈ A, ∑ i : Fin n, (if i ∈ S then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ S ∈ A, S.card := by simp
      _ = _ := by simp [Finset.sum_congr rfl hs]
  have hsum' : (∑ i : Fin n, ((A.filter (i ∈ ·)).card : ℝ)) = (A.card : ℝ)*s := by
    exact_mod_cast hsum
  calc
    _ ≤ ∑ i : Fin n, ((A.filter (i ∈ ·)).card : ℝ) * (A.card : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le A (i ∈ ·))
        (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hsum']; ring

/-- Fix one outcome of a finite random choice while simultaneously controlling
    two nonnegative quantities. In the construction these are failure probability
    and expected squared norm over the graph after fixing all retained sets. -/
theorem fix_two_averages {α : Type*} [Fintype α] (w F N : α → ℝ) {δ E : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hwSum : ∑ a, w a = 1)
    (hF : ∀ a, 0 ≤ F a) (hN : ∀ a, 0 ≤ N a) (hδ : 0 < δ) (hE : 0 < E)
    (hf : ∑ a, w a * F a ≤ δ) (hn : ∑ a, w a * N a ≤ E) :
    ∃ a, F a ≤ 2*δ ∧ N a ≤ 2*E := by
  classical
  let cost := fun a => F a / δ + N a / E
  have hmean : (∑ a, w a * cost a) ≤ 2 := by
    simp only [cost, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
    linarith [(div_le_one hδ).mpr hf, (div_le_one hE).mpr hn]
  obtain ⟨a, hcheap⟩ : ∃ a, cost a ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha⟩ : ∃ a, 0 < w a := by
      by_contra! hneg
      have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hneg i)
      linarith
    have hlt : (∑ a, w a * 2) < ∑ a, w a * cost a :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hw i))
        ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (h a) ha⟩
    rw [← Finset.sum_mul, hwSum, one_mul] at hlt
    exact (not_lt_of_ge hmean) hlt
  dsimp [cost] at hcheap
  refine ⟨a, (div_le_iff₀ hδ).mp ?_, (div_le_iff₀ hE).mp ?_⟩
  · linarith [div_nonneg (hN a) hE.le]
  · linarith [div_nonneg (hF a) hδ.le]

/-- Count sequences for which block b is the first occupied block and has just
    one candidate. The coordinates after b are unrestricted. -/
def firstUnique {B : ℕ} (b : Fin B) : Set (Fin B → ℕ) :=
  {z | z b = 1 ∧ ∀ j < b, z j = 0}

theorem prob_firstUnique {B : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ] (b : Fin B) :
    (Measure.pi (fun _ : Fin B => μ)).real (firstUnique b) =
      μ.real {1} * (μ.real {0})^b.val := by
  classical
  let J := Finset.Iio b
  let box := fun j : Fin B => if j = b then ({1} : Set ℕ) else {0}
  have hset : firstUnique b = ((insert b J : Finset _): Set _).pi box := by
    ext z
    constructor
    · rintro ⟨hb,hprev⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [box] using hb
      · have hjb : j < b := Finset.mem_Iio.mp hj
        simpa [box,hjb.ne] using hprev j hjb
    · intro h
      constructor
      · simpa [box] using h b (Finset.mem_insert_self _ _)
      · intro j hj
        simpa [box,hj.ne] using h j (Finset.mem_insert_of_mem (Finset.mem_Iio.mpr hj))
  have hprod : (∏ j ∈ J, μ (box j)) = μ {0} ^ b.val := by
    have he : ∀ j ∈ J, μ (box j) = μ {0} := fun j hj => by
      simp [box, (Finset.mem_Iio.mp hj).ne]
    rw [Finset.prod_congr rfl he, Finset.prod_const, Fin.card_Iio]
  have hb : b ∉ J := by simp [J]
  simp only [measureReal_def, hset, Measure.pi_pi_finset, Finset.prod_insert hb,
    hprod, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp [box]

/-- Exact geometric probability for disjoint first-occupied-block events.
    This applies to the law of any IID block counts, including the retained
    clique counts once their independent common law has been established. -/
theorem prob_some_firstUnique {B : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin B => μ)).real (⋃ b : Fin B, firstUnique b) =
      μ.real {1} * ∑ b : Fin B, (μ.real {0})^b.val := by
  have hd : Pairwise (Function.onFun Disjoint (@firstUnique B)) := by
    intro b c h
    apply Set.disjoint_left.mpr
    intro z hb hc
    rcases lt_or_gt_of_ne h with h | h
    · exact (Nat.one_ne_zero (hb.1.symm.trans (hc.2 b h)))
    · exact (Nat.one_ne_zero (hc.1.symm.trans (hb.2 c h)))
  rw [measureReal_iUnion_fintype hd (fun _ => .of_discrete), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact prob_firstUnique μ b

/-- The failure estimate from Section 3: all blocks empty, or the first
    nonempty block contains more than one retained clique. -/
theorem prob_no_firstUnique_le {B : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (he : μ.real {0} < 1) :
    (Measure.pi (fun _ : Fin B => μ)).real (⋃ b : Fin B, firstUnique b)ᶜ ≤
      (μ.real {0})^B + (1-μ.real {0}-μ.real {1})/(1-μ.real {0}) := by
  classical
  let e := μ.real {0}
  let o := μ.real {1}
  have hsum : (∑ b : Fin B, e^b.val) * (1-e) = 1-e^B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => e^i)]
    exact geom_sum_mul_neg e B
  have hnon : 0 ≤ 1-e-o := by
    have sub : ({1} : Set ℕ) ⊆ ({0} : Set ℕ)ᶜ := by simp
    have h := measureReal_mono (μ := μ) sub
    rw [probReal_compl_eq_one_sub (.of_discrete)] at h
    dsimp [e,o]; linarith
  rw [probReal_compl_eq_one_sub (.of_discrete), prob_some_firstUnique]
  change 1-o*(∑ b : Fin B, e^b.val) ≤ e^B + (1-e-o)/(1-e)
  have hd : 0 < 1-e := sub_pos.mpr he
  rw [add_comm (e^B), ← sub_le_iff_le_add, le_div_iff₀ hd]
  have hsum' : (∑ b : Fin B, e^b.val) * o * (1-e) = (1-e^B)*o := by
    rw [← hsum]; ring
  have ep : 0 ≤ e^B := pow_nonneg measureReal_nonneg _
  nlinarith only [hsum', mul_nonneg ep hnon]

/-- Consequences of the first two factorial moments of a candidate count.
    The first component controls empty blocks; the second controls collisions. -/
theorem count_moment_probabilities (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hfac : Integrable (fun k : ℕ => (k : ℝ)*((k : ℝ)-1)) μ) :
    (∫ k : ℕ, (k : ℝ) ∂μ) - (∫ k : ℕ, (k : ℝ)*((k : ℝ)-1) ∂μ)/2 ≤ 1-μ.real {0} ∧
    μ.real {k : ℕ | 2 ≤ k} ≤ (∫ k : ℕ, (k : ℝ)*((k : ℝ)-1) ∂μ)/2 := by
  classical
  let fac : ℕ → ℝ := fun k => (k : ℝ)*((k : ℝ)-1)
  let pos : Set ℕ := ({0} : Set ℕ)ᶜ
  let two : Set ℕ := {k | 2 ≤ k}
  have iFac : Integrable (fun k => fac k * (1/2 : ℝ)) μ := hfac.mul_const _
  have iPos : Integrable (pos.indicator (1 : ℕ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator .of_discrete
  have iTwo : Integrable (two.indicator (1 : ℕ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator .of_discrete
  have first : ∀ k : ℕ, (k : ℝ) ≤ pos.indicator 1 k + fac k * (1/2 : ℝ) := by
    intro k
    rcases k with _ | k
    · simp [pos,fac]
    · have t : 0 ≤ (k : ℝ)*((k:ℝ)-1) := by
        rcases k with _ | k
        · norm_num
        · simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
      simp [pos,fac,Set.indicator]
      nlinarith
  have second : ∀ k : ℕ, two.indicator (1 : ℕ → ℝ) k ≤ fac k * (1/2 : ℝ) := by
    intro k
    rcases k with _ | (_ | k)
    · norm_num [two,fac,Set.indicator]
    · norm_num [two,fac,Set.indicator]
    · have ht : 2 ≤ k+1+1 := by omega
      simp [two,fac,Set.indicator,ht]
      nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hf := integral_mono hint (iPos.add iFac) first
  have hs := integral_mono iTwo iFac second
  simp only [Pi.add_apply] at hf
  rw [integral_add iPos iFac, integral_indicator_one (.of_discrete),
    integral_mul_const, show μ.real pos = _ from probReal_compl_eq_one_sub (.of_discrete)] at hf
  rw [integral_indicator_one (.of_discrete), integral_mul_const] at hs
  dsimp [fac,two] at hf hs
  constructor <;> linarith

/-- The first-occupied-block error is at most 4λ for the moments in
    equation (18) and B ≥ 1/λ²; in particular it is O(1/log n) when
    λ=1/log n and B is the ceiling of (log n)². -/
theorem first_block_failure_of_moments {B : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hB : 1 ≤ (B : ℝ)*r^2)
    (hint : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hfac : Integrable (fun k : ℕ => (k : ℝ)*((k : ℝ)-1)) μ)
    (hmean : (∫ k : ℕ, (k : ℝ) ∂μ) = r)
    (hsecond : (∫ k : ℕ, (k : ℝ)*((k : ℝ)-1) ∂μ) ≤ 2*r^2) :
    (Measure.pi (fun _ : Fin B => μ)).real (⋃ b : Fin B, firstUnique b)ᶜ ≤ 4*r := by
  classical
  let e := μ.real {0}
  have e0 : 0 ≤ e := measureReal_nonneg
  obtain ⟨hocc, hcoll⟩ := count_moment_probabilities μ hint hfac
  rw [hmean] at hocc
  have hnon : r/2 ≤ 1-e := by
    dsimp [e]; nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr')]
  have he : e < 1 := by linarith
  have hd : 1-e-μ.real {1} ≤ r^2 := by
    have hset : {k : ℕ | 2 ≤ k} = (({0} : Set ℕ) ∪ {1})ᶜ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [hset, probReal_compl_eq_one_sub .of_discrete, measureReal_union (by simp) .of_discrete] at hcoll
    dsimp [e]; linarith
  have hfrac : (1-e-μ.real {1}) / (1-e) ≤ 2*r := by
    apply (div_le_iff₀ (sub_pos.mpr he)).mpr
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hnon)]
  have hpow : e^B ≤ 2*r := by
    have hden : 0 < 1+(B:ℝ)*(1-e) := by positivity
    have hbern := one_add_mul_le_pow (show (-2:ℝ) ≤ 1-e by linarith) B
    have hbound : e^B*(1+(B:ℝ)*(1-e)) ≤ 1 := calc
      _ ≤ e^B*(1+(1-e))^B := mul_le_mul_of_nonneg_left hbern (pow_nonneg e0 _)
      _ = (e*(1+(1-e)))^B := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg e0 (by linarith)) (by nlinarith [sq_nonneg (1-e)])
    apply le_of_mul_le_mul_right _ hden
    apply hbound.trans (hB.trans _)
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hr.le) (sub_nonneg.mpr hnon)]
  have hfail := prob_no_firstUnique_le (B := B) μ he
  change _ ≤ e^B + (1-e-μ.real {1})/(1-e) at hfail
  linarith

end
end CliqueSearch
