import PlantedColoring.PatternCount

import Mathlib.Tactic.LinearCombination

/-! Separate the connected untruncated moment into the true diagonal assignment,
the lower-order leading diagrams, and the positive-surplus or external remainder. -/
noncomputable section
open scoped Classical BigOperators
open Finset
namespace PlantedColoring.RowDecomposition
open GraphLaw (Edge)
open RawExpansion DiagramMoments LeadingPatterns
variable {W H : Type*} [Fintype W] [LinearOrder W] [Fintype H]
variable (copies : Copies W H) (F : Finset (Edge W))

/-- The diagram which inserts `F` at exactly one of its own edges. -/
def diagonal (i : H) (hi : F ∈ copies i) (e : F) : Diagram copies F :=
  fun j => if j = e then .inr ⟨i,⟨F,mem_filter.mpr ⟨hi,j.property⟩⟩⟩ else .inl true

omit [Fintype W] [Fintype H] in
theorem diagonal_injective (i : H) (hi : F ∈ copies i) :
    Function.Injective (diagonal copies F i hi) := by
  intro e j hh
  by_contra he
  have h := congrFun hh e
  simp [diagonal,he] at h

omit [Fintype W] [Fintype H] in
private theorem diagonal_even (i : H) (hi : F ∈ copies i) (e : F) (p : Edge W) :
    Even (RawExpansion.multiplicity (diagonal copies F i hi e) p) := by
  classical
  have hroot : pilots (diagonal copies F i hi e e) = F.erase e.val := by simp [diagonal,pilots]
  have hbase (j : F) (hj : j ≠ e) : pilots (diagonal copies F i hi e j) = {j.val} := by
    simp [diagonal,pilots,hj]
  unfold RawExpansion.multiplicity
  rw [Finset.sum_boole]
  by_cases hp : p ∈ F.erase e.val
  · obtain ⟨hne,hpF⟩ := mem_erase.mp hp
    let z : F := ⟨p,hpF⟩
    have hez : e ≠ z := fun hh => hne ((congrArg Subtype.val hh).symm)
    have hh : (univ.filter fun j : F => p ∈ pilots (diagonal copies F i hi e j)) = {e,z} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      by_cases he : j = e
      · subst j
        simp only [hroot,true_or,iff_true]
        exact hp
      · simp only [hbase j he,mem_singleton,he,false_or]
        exact ⟨fun hh => Subtype.ext hh.symm,fun hh => (congrArg Subtype.val hh).symm⟩
    rw [hh,card_pair hez]
    decide
  · have hh : (univ.filter fun j : F => p ∈ pilots (diagonal copies F i hi e j)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := (mem_filter.mp hj).2
      by_cases he : j = e
      · subst j; rw [hroot] at h; exact hp h
      · have hpeq : p = j.val := by simpa only [hbase j he,mem_singleton] using h
        exact hp (mem_erase.mpr ⟨fun hh => he (Subtype.ext (hpeq.symm.trans hh)),hpeq ▸ j.property⟩)
    rw [hh,card_empty]; exact ⟨0,rfl⟩

def normalizedTerm (ord : H → ℕ) (q : ℕ) (β : H → ℝ) (d : Diagram copies F) : ℝ :=
  (q:ℝ)^((edgeVertices F).card-1) * avg (localFactor ord β d (q := q)) *
    (if ∀ p, Even (RawExpansion.multiplicity d p) then 1 else 0)

def properMass (q : ℕ) : ℝ := avg (fun c : W → Fin q =>
  if ∀ e : F, c e.val.val.1 ≠ c e.val.val.2 then 1 else 0)

omit [Fintype H] in
theorem actual_diagonal (ord : H → ℕ) (i : H) (hi : F ∈ copies i)
    (hord : ord i = (edgeVertices F).card) (ho : 1 ≤ ord i)
    (q : ℕ) (hq : 0 < q) (β : H → ℝ) :
    ∑ e : F, normalizedTerm copies F ord q β (diagonal copies F i hi e) =
      (F.card * (1/2:ℝ)^(F.card-1) * properMass F q) * β i := by
  have ht (e : F) : normalizedTerm copies F ord q β (diagonal copies F i hi e) =
      β i * (1/2:ℝ)^(F.card-1)*properMass F q := by
    rw [normalizedTerm, if_pos (diagonal_even copies F i hi e),mul_one,←hord]
    exact raw_diagonal_term hq _ ord β e i ⟨F,mem_filter.mpr ⟨hi,e.property⟩⟩
      (by simp [diagonal]) ho (fun j hj => by simp [diagonal,hj])
  simp_rw [ht]
  simp; ring

/-- Lower leading diagrams have no external vertices and no incidence
surplus. The diagonal assignments have already been extracted. -/
def leadingLower (ord : H → ℕ) (i : H) (hi : F ∈ copies i) : Finset (Diagram copies F) :=
  univ.filter fun d => d ∉ univ.image (diagonal copies F i hi) ∧
    externalCount d = 0 ∧ surplus d ord = 0

def remainder (ord : H → ℕ) (i : H) (hi : F ∈ copies i) : Finset (Diagram copies F) :=
  univ.filter fun d => d ∉ univ.image (diagonal copies F i hi) ∧
    ¬(externalCount d = 0 ∧ surplus d ord = 0)

/-- The three sums are an exact identity for the genuine `GraphLaw.raw` moment. -/
theorem row_identity (ord : H → ℕ) (i : H) (hi : F ∈ copies i)
    (hord : ord i = (edgeVertices F).card) (ho : 1 ≤ ord i)
    (q : ℕ) (hq : 0 < q) (β : H → ℝ) :
    (q:ℝ)^((edgeVertices F).card-1) *
      avg (fun x : (W → Fin q) × Fourier.Cube (Edge W) =>
        ∏ e ∈ F, GraphLaw.raw x.1 x.2 ord copies β e) =
      (F.card * (1/2:ℝ)^(F.card-1) * properMass F q) * β i +
      (∑ d ∈ leadingLower copies F ord i hi, normalizedTerm copies F ord q β d) +
      (∑ d ∈ remainder copies F ord i hi, normalizedTerm copies F ord q β d) := by
  classical
  rw [← actual_diagonal copies F ord i hi hord ho q hq β,raw_moment_eq_sum,Finset.mul_sum]
  simp only [← mul_assoc]
  let D := univ.image (diagonal copies F i hi)
  let T := normalizedTerm copies F ord q β
  have hdiag : (∑ e : F, T (diagonal copies F i hi e)) = ∑ d ∈ D, T d :=
    (sum_image (diagonal_injective copies F i hi).injOn).symm
  rw [hdiag]
  rw [leadingLower,remainder,sum_filter,sum_filter]
  have hD : (∑ d ∈ D, T d) = ∑ d, if d ∈ D then T d else 0 := by
    rw [← sum_filter]; simp
  rw [hD,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  change T d = ((if d ∈ D then T d else 0) +
    (if d ∉ D ∧ externalCount d = 0 ∧ surplus d ord = 0 then T d else 0)) +
    (if d ∉ D ∧ ¬(externalCount d = 0 ∧ surplus d ord = 0) then T d else 0)
  by_cases hd : d ∈ D <;> by_cases hs : externalCount d = 0 ∧ surplus d ord = 0 <;>
    simp only [hd,hs,not_true_eq_false,not_false_eq_true,true_and,false_and,if_true,if_false,
      add_zero,zero_add]

private theorem leading_small (ord : H → ℕ) (i : H)
    (htype : ∀ t, F ∈ copies t ↔ t = i)
    (hord : ∀ t K, K ∈ copies t → ord t = (edgeVertices K).card)
    {d : Diagram copies F} (hd : d ∈ leadingLower copies F ord i ((htype i).mpr rfl))
    (hp : ∀ p, Even (RawExpansion.multiplicity d p)) :
    ∀ e ∈ insertionRoots d, choiceOrder ord (d e) < (edgeVertices F).card := by
  obtain ⟨hn,hw,hΔ⟩ := (mem_filter.mp hd).2
  rcases classify_zero_surplus d ord hord hw hΔ hp with h | ⟨e,t,K,he,_,hF,_,hb⟩
  · exact h
  · exfalso
    have hKt := (mem_filter.mp K.property).1
    rw [hF] at hKt
    obtain rfl := (htype t).mp hKt
    apply hn
    apply mem_image.mpr
    refine ⟨e,mem_univ _,?_⟩
    funext j
    by_cases hj : j = e
    · subst j
      rw [he]
      simp [diagonal]
      exact Subtype.ext hF.symm
    · simp [diagonal,hj,hb j hj]

omit [Fintype W] [Fintype H] in
private theorem local_agree {ord : H → ℕ} {β β' : H → ℝ} {d : Diagram copies F}
    (hsmall : ∀ e ∈ insertionRoots d, choiceOrder ord (d e) < (edgeVertices F).card)
    (hβ : ∀ t, ord t < (edgeVertices F).card → β t = β' t) (q : ℕ) (c : W → Fin q) :
    localFactor ord β d c = localFactor ord β' d c := by
  apply prod_congr rfl
  intro e _
  congr 1
  cases he : d e with
  | inl b => cases b <;> rfl
  | inr x =>
    obtain ⟨t,K⟩ := x
    have h := hsmall e (by simp [insertionRoots,he])
    rw [he] at h
    simp [scalar,hβ t h]

/-- The leading lower sum does not depend on any equal- or higher-order parameter.
This is an identity at finite `q`. -/
theorem lower_only (ord : H → ℕ) (i : H) (htype : ∀ t, F ∈ copies t ↔ t = i)
    (hord : ∀ t K, K ∈ copies t → ord t = (edgeVertices K).card)
    (β β' : H → ℝ) (hβ : ∀ t, ord t < (edgeVertices F).card → β t = β' t) (q : ℕ) :
    (∑ d ∈ leadingLower copies F ord i ((htype i).mpr rfl), normalizedTerm copies F ord q β d) =
    ∑ d ∈ leadingLower copies F ord i ((htype i).mpr rfl), normalizedTerm copies F ord q β' d := by
  apply sum_congr rfl
  intro d hd
  by_cases hp : ∀ p, Even (RawExpansion.multiplicity d p)
  · have he := funext (local_agree copies F (leading_small copies F ord i htype hord hd hp) hβ q)
    simp [normalizedTerm,he]
  · simp only [normalizedTerm,if_neg hp,mul_zero]

omit [Fintype W] [Fintype H] in
/-- The exponent of the scalar weight is exactly the sum of insertion costs. -/
private theorem total_cost (ord : H → ℕ) (d : Diagram copies F) :
    (∑ e ∈ insertionRoots d, (choiceOrder ord (d e)-1)) = ∑ e : F, choiceCost ord (d e) := by
  rw [insertionRoots,sum_filter]
  apply sum_congr rfl
  intro e _
  cases d e with
  | inl b => cases b <;> rfl
  | inr x => rfl

omit [Fintype H] in
/-- The only geometric input is the incidence inequality for a surviving
diagram. Both the scalar and color estimates are for the actual term. -/
theorem term_bound (ord : H → ℕ) (ho : ∀ t, 1 ≤ ord t) (q : ℕ) (hq : 0 < q)
    (β : H → ℝ) (M : ℝ) (hM : 1 ≤ M) (hβ : ∀ t, |β t| ≤ M) (d : Diagram copies F)
    (hinc : (∀ p, Even (RawExpansion.multiplicity d p)) →
      (edgeVertices F).card-1+2*externalCount d ≤
        forcedRank (forcedGraph d) + ∑ e : F, choiceCost ord (d e)) :
    |normalizedTerm copies F ord q β d| ≤ M^F.card / (q:ℝ)^(2*externalCount d + surplus d ord) := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hMR : 0 ≤ M := le_trans zero_le_one hM
  by_cases hp : ∀ p, Even (RawExpansion.multiplicity d p)
  · let l (e : F) := e.val.val.1
    let r (e : F) := e.val.val.2
    let extra := extraColors (q := q) (fun e => forced (d e)) l r
    let a := ∏ e : F, scalar q ord β (d e)
    have hfactor : localFactor ord β d (q := q) =
        fun c => a * colorMask (forcedGraph d) extra c := by
      funext c
      exact localFactor_colors ord β d id l r (fun _ => rfl) (fun _ => rfl) c
    have hc := abs_colorMass_le (forcedGraph d) q hq extra
    have hi : @Pi.instFintype W (fun _ => Fin q) (Classical.decEq W) ‹Fintype W›
        (fun _ => Fin.fintype q) =
      @Pi.instFintype W (fun _ => Fin q) LinearOrder.toDecidableEq ‹Fintype W›
        (fun _ => Fin.fintype q) := Subsingleton.elim _ _
    rw [hi] at hc
    have hs := product_scalar_bound q hq ord ho β M hM hβ d
    change |a| ≤ _ at hs
    have he : forcedRank (forcedGraph d) + ∑ e : F, choiceCost ord (d e) =
        (edgeVertices F).card-1 + (2*externalCount d + surplus d ord) := by
      unfold surplus
      rw [total_cost]
      have := hinc hp
      omega
    rw [normalizedTerm,if_pos hp,mul_one,hfactor,avg_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hqR.le _)]
    calc
      _ ≤ (q:ℝ)^((edgeVertices F).card-1) *
          ((M^F.card / (q:ℝ)^(∑ e : F, choiceCost ord (d e))) * ((q:ℝ)^forcedRank (forcedGraph d))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs hc (abs_nonneg _) (by positivity)) (by positivity)
      _ = (q:ℝ)^((edgeVertices F).card-1) * M^F.card /
          (q:ℝ)^(forcedRank (forcedGraph d) + ∑ e : F, choiceCost ord (d e)) := by
        rw [pow_add]; ring
      _ = _ := by rw [he,pow_add]; field_simp
  · simp only [normalizedTerm,if_neg hp,mul_zero,abs_zero]
    positivity

theorem properMass_bounds (q : ℕ) (hq : 0 < q) :
    1-(F.card:ℝ)/q ≤ properMass F q ∧ properMass F q ≤ 1 := by
  let l (e : F) := e.val.val.1
  let r (e : F) := e.val.val.2
  have h := proper_probability (univ : Finset F) l r (fun e _ => e.val.property.ne) q hq
  have hi : @Pi.instFintype W (fun _ => Fin q) (Classical.decEq W) ‹Fintype W›
        (fun _ => Fin.fintype q) =
      @Pi.instFintype W (fun _ => Fin q) LinearOrder.toDecidableEq ‹Fintype W›
        (fun _ => Fin.fintype q) := Subsingleton.elim _ _
  rw [hi] at h
  simpa only [properOn,mem_univ,forall_const,card_univ,Fintype.card_coe,properMass,l,r] using h

/-- Finite incidence implication required for any diagram with even pilot multiplicities. -/
def HasRank (ord : H → ℕ) := ∀ d : Diagram copies F,
  (∀ p, Even (RawExpansion.multiplicity d p)) →
    (edgeVertices F).card-1+2*externalCount d ≤
      forcedRank (forcedGraph d) + ∑ e : F, choiceCost ord (d e)

section Uniform
variable {n h : ℕ} (ord : Fin h → ℕ) (pattern : (t : Fin h) → Finset (Edge (Fin (ord t))))
variable (S : Finset (Edge (Fin n)))
open PatternCount
open MomentMap (families)

def countFactor (h L d : ℕ) : ℝ := (((h+L+5)*d:ℕ):ℝ)^((h+L+5)*d)

/-- The finite lower sum is uniformly bounded using the smaller parameters only. -/
theorem lower_bound (hs : Spans ord pattern) (hne : S.Nonempty) (L : ℕ)
    (hL : ∀ t, ord t ≤ L) (ho : ∀ t, 1 ≤ ord t) (i : Fin h)
    (htype : ∀ t, S ∈ families ord pattern n t ↔ t=i)
    (hinc : HasRank (families ord pattern n) S ord)
    (q : ℕ) (hq : 0 < q) (β : Fin h → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hβ : ∀ t, ord t < (edgeVertices S).card → |β t| ≤ M) :
    |∑ d ∈ leadingLower (families ord pattern n) S ord i ((htype i).mpr rfl),
      normalizedTerm (families ord pattern n) S ord q β d| ≤ countFactor h L S.card * M^S.card := by
  classical
  let A := families ord pattern n
  let D := leadingLower A S ord i ((htype i).mpr rfl)
  let β' (t : Fin h) : ℝ := if ord t < (edgeVertices S).card then β t else 0
  have hMR := le_trans zero_le_one hM
  have hbo (t : Fin h) : |β' t| ≤ M := by
    by_cases hx : ord t < (edgeVertices S).card
    · simpa [β',hx] using hβ t hx
    · simp [β',hx,hMR]
  have hsmall (t : Fin h) (ht : ord t < (edgeVertices S).card) : β t = β' t := by simp [β',ht]
  rw [lower_only _ S ord i htype (fun _ _ hk => copy_order ord pattern hs hk) β β' hsmall q]
  have hcard : (D.card:ℝ) ≤ countFactor h L S.card := by
    let f (d : D) : Stratum ord pattern S 0 := ⟨d.val,(mem_filter.mp d.property).2.2.1⟩
    have hf : Function.Injective f := fun _ _ hx => Subtype.ext (congrArg (fun z : Stratum ord pattern S 0 => z.val) hx)
    have hc := (Fintype.card_le_of_injective _ hf).trans (pattern_bound ord pattern hs S hne 0 L hL)
    have hnat : D.card ≤ ((h+L+5)*S.card)^((h+L+5)*S.card) := by simpa using hc
    unfold countFactor
    exact_mod_cast hnat
  calc
    _ ≤ ∑ d ∈ D, |normalizedTerm A S ord q β' d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, M^S.card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨_,hw,hΔ⟩ := (mem_filter.mp hd).2
      simpa only [hw,hΔ,Nat.mul_zero,Nat.add_zero,pow_zero,div_one] using
        term_bound A S ord ho q hq β' M hM hbo d (hinc d)
    _ = D.card * M^S.card := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

theorem remainder_bound (hs : Spans ord pattern) (hne : S.Nonempty) (L : ℕ)
    (hL : ∀ t, ord t ≤ L) (ho : ∀ t, 1 ≤ ord t) (i : Fin h)
    (hi : S ∈ families ord pattern n i) (hinc : HasRank (families ord pattern n) S ord)
    (q : ℕ) (hq : 0 < q) (hratio : (n:ℝ)/(q:ℝ)^2 ≤ 1)
    (β : Fin h → ℝ) (M : ℝ) (hM : 1 ≤ M) (hβ : ∀ t, |β t| ≤ M) :
    |∑ d ∈ remainder (families ord pattern n) S ord i hi,
      normalizedTerm (families ord pattern n) S ord q β d| ≤
    (S.card*L+1:ℕ) * (countFactor h L S.card * M^S.card) * (1/(q:ℝ) + n/(q:ℝ)^2) := by
  classical
  let A := families ord pattern n
  let D := remainder A S ord i hi
  let g (d : Diagram A S) := if d ∈ D then normalizedTerm A S ord q β d else 0
  let ρ : ℝ := n/(q:ℝ)^2
  let B := countFactor h L S.card * M^S.card
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hMR := le_trans zero_le_one hM
  have hB : 0 ≤ B := by dsimp [B,countFactor]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hgat (w b : ℕ) (hw : b = 0 ∨ (w = 0 ∧ b = 1)) (d : Stratum ord pattern S w) :
      |g d.val| ≤ M^S.card / (q:ℝ)^(b+2*w) := by
    by_cases hd : d.val ∈ D
    · obtain ⟨_,hn⟩ := (mem_filter.mp hd).2
      have hdel : b ≤ surplus d.val ord := by
        rcases hw with rfl | ⟨rfl,rfl⟩
        · omega
        · have hw0 := d.property
          by_contra! hz
          exact hn ⟨hw0,by omega⟩
      rw [show g d.val = normalizedTerm A S ord q β d.val from if_pos hd]
      apply (term_bound A S ord ho q hq β M hM hβ d.val (hinc d.val)).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ hq1 (by rw [d.property]; omega)
    · simp [g,hd]; positivity
  have hsumw (w : ℕ) :
      |∑ d : Stratum ord pattern S w, g d.val| ≤ B*(1/(q:ℝ)+ρ) := by
    by_cases hw : w = 0
    · subst w
      have hh := weighted_stratum ord pattern hs S hne 0 L 1 hL q (M^S.card)
        (by positivity) (by positivity) (fun d => g d.val) (hgat 0 1 (Or.inr ⟨rfl,rfl⟩))
      apply hh.trans
      change countFactor h L S.card * ρ^0 * M^S.card / (q:ℝ)^1 ≤ _
      simp only [pow_zero,mul_one,pow_one]
      change B/(q:ℝ) ≤ _
      rw [div_eq_mul_inv,one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hρ) hB
    · have hh := weighted_stratum ord pattern hs S hne w L 0 hL q (M^S.card)
        (by positivity) (by positivity) (fun d => g d.val) (hgat w 0 (Or.inl rfl))
      apply hh.trans
      change countFactor h L S.card * ρ^w * M^S.card / (q:ℝ)^0 ≤ _
      simp only [pow_zero,div_one]
      have hrw : ρ^w ≤ ρ := by
        simpa using pow_le_pow_of_le_one hρ hratio (show 1 ≤ w by omega)
      calc
        _ = B * ρ^w := by dsimp [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (hrw.trans (le_add_of_nonneg_left (by positivity))) hB
  have hsum : (∑ d ∈ D, normalizedTerm A S ord q β d) = ∑ d, g d := by
    simp only [g,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsum,sum_by_external ord pattern S L hL g]
  calc
    _ ≤ ∑ w ∈ range (S.card*L+1), |∑ d : Stratum ord pattern S w, g d.val| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ range (S.card*L+1), B*(1/(q:ℝ)+ρ) := sum_le_sum fun w _ => hsumw w
    _ = _ := by simp [ρ,B,mul_assoc]

/-- The finite bound needed for the two faces of a coordinate box: the
first term depends on radii of smaller coordinates, while the second uses
the whole box but vanishes when the two palette ratios vanish. -/
theorem row_error (hs : Spans ord pattern) (hne : S.Nonempty) (L : ℕ)
    (hL : ∀ t, ord t ≤ L) (ho : ∀ t, 1 ≤ ord t) (i : Fin h)
    (htype : ∀ t, S ∈ families ord pattern n t ↔ t=i)
    (hinc : HasRank (families ord pattern n) S ord)
    (q : ℕ) (hq : 0 < q) (hratio : (n:ℝ)/(q:ℝ)^2 ≤ 1)
    (β : Fin h → ℝ) (small large : ℝ) (hs1 : 1 ≤ small) (hl1 : 1 ≤ large)
    (hsmall : ∀ t, ord t < (edgeVertices S).card → |β t| ≤ small)
    (hlarge : ∀ t, |β t| ≤ large) :
    |(q:ℝ)^((edgeVertices S).card-1) *
       avg (fun x : (Fin n → Fin q) × Fourier.Cube (Edge (Fin n)) =>
        ∏ e ∈ S, GraphLaw.raw x.1 x.2 ord (families ord pattern n) β e) -
      (S.card * (1/2:ℝ)^(S.card-1) * properMass S q) * β i| ≤
      countFactor h L S.card * small^S.card +
      (S.card*L+1:ℕ) * (countFactor h L S.card * large^S.card) * (1/(q:ℝ) + n/(q:ℝ)^2) := by
  have hi := (htype i).mpr rfl
  rw [row_identity _ S ord i hi (copy_order ord pattern hs hi) (ho i) q hq β]
  rw [show ∀ a b c : ℝ, a+b+c-a = b+c from fun _ _ _ => by ring]
  apply (abs_add_le ..).trans
  exact add_le_add (lower_bound ord pattern S hs hne L hL ho i htype hinc q hq β small hs1 hsmall)
    (remainder_bound ord pattern S hs hne L hL ho i hi hinc q hq hratio β large hl1 hlarge)

/-- The diagonal is uniformly positive once the palette has twice as many
colors as there are edges in the fixed template. -/
theorem row_diagonal_lower {q : ℕ} (hq : 0 < q) (hsize : 2*S.card ≤ q) :
    (S.card:ℝ)*(1/2:ℝ)^(S.card-1)/2 ≤
      (S.card:ℝ)*(1/2:ℝ)^(S.card-1)*properMass S q := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hsizeR : (2:ℝ)*S.card ≤ q := by exact_mod_cast hsize
  have h : (S.card:ℝ)/q ≤ 1/2 := (div_le_iff₀ hqR).mpr (by linarith)
  have hlo := (properMass_bounds S q hq).1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Uniform
section RestrictRank
variable {I U V : Type*} [Fintype U] [Fintype V]

omit [Fintype U] in
private theorem respects_pairs {C : Type*} (flags : I → Bool) (l r : I → U) (c : U → C) :
    respects (equalGraph flags l r) c ↔ ∀ i, flags i = true → c (l i) = c (r i) := by
  constructor
  · intro hh i hi
    by_cases he : l i = r i
    · rw [he]
    · exact hh ⟨he,i,hi,Or.inl ⟨rfl,rfl⟩⟩
  · rintro hh _ _ ⟨_,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hh i hi
    · exact (hh i hi).symm

/-- Adding unused ambient vertices to a graph of forced equalities leaves
its rank exactly unchanged. -/
theorem forced_rank_embedding (f : U ↪ V) (flags : I → Bool) (l r : I → U) :
    forcedRank (equalGraph flags (f ∘ l) (f ∘ r)) = forcedRank (equalGraph flags l r) := by
  classical
  let G := equalGraph flags (f ∘ l) (f ∘ r)
  let g := equalGraph flags l r
  have hc (c : V → Fin 2) : respects G c ↔ respects g (c ∘ f) := by
    simp only [G,g,respects_pairs,Function.comp_apply]
  have hmass : ((2:ℝ)^forcedRank G)⁻¹ = ((2:ℝ)^forcedRank g)⁻¹ := by
    calc
      _ = avg (fun c : V → Fin 2 => if respects G c then (1:ℝ) else 0) := by
        simpa only [Nat.cast_ofNat] using (equality_mass G 2 (by decide)).symm
      _ = avg (fun c : V → Fin 2 => if respects g (c ∘ f) then (1:ℝ) else 0) := by simp only [hc]
      _ = avg (fun c : U → Fin 2 => if respects g c then (1:ℝ) else 0) :=
        avg_restriction f (fun c : U → Fin 2 => if respects g c then (1:ℝ) else 0)
      _ = _ := by simpa only [Nat.cast_ofNat] using equality_mass g 2 (by decide)
  have hp : (2:ℕ)^forcedRank G = 2^forcedRank g := by exact_mod_cast inv_inj.mp hmass
  exact Nat.pow_right_injective (by decide : 1 < 2) hp

end RestrictRank
end PlantedColoring.RowDecomposition
