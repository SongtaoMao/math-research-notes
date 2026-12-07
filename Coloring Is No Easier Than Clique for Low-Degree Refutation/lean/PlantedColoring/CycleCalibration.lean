import PlantedColoring.TriangleCalibration

/-! Concrete four-cycle calculations in the catalogue moment expansion. -/
noncomputable section
open scoped BigOperators
open Finset
namespace PlantedColoring.CycleCalibration
open GraphLaw Fourier MomentMap LeadingPatterns PatternCount RowDecomposition Catalogue
open TriangleCalibration

abbrev E (n : ℕ) := Edge (Fin n)

private def edge4 (x y : Fin 4) (h : x < y) : E 4 := ⟨(x,y),h⟩
local macro "ed(" a:num "," b:num ")" : term => `(edge4 $a $b (by decide))

def square : Finset (E 4) := {ed(0,1),ed(1,2),ed(2,3),ed(0,3)}

theorem square_card : square.card=4 := by decide

theorem square_vertices : edgeVertices square=univ := by decide

private theorem occupied : ∀ U ∈ square.powerset,
    3 ≤ U.card → (edgeVertices U).card = 4 := by decide

def embedded {n : ℕ} (f : Fin 4 ↪ Fin n) := square.image (relabel f)

/-- Three or more distinct edges of an embedded four-cycle collectively use all four vertices. -/
theorem occupied_of_subset {n : ℕ} (f : Fin 4 ↪ Fin n) {D : Finset (E n)}
    (hD : D ⊆ embedded f) (hc : 3 ≤ D.card) : (edgeVertices D).card=4 := by
  classical
  let U := square.filter fun e => relabel f e ∈ D
  have hU : U.image (relabel f) = D := by
    ext e
    constructor
    · rintro he
      obtain ⟨g,hg,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hg).2
    · intro he
      obtain ⟨g,hg,rfl⟩ := mem_image.mp (hD he)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hg,he⟩)
  rw [←hU,card_image_of_injective _ (Equivariance.relabel_injective f)] at hc
  rw [←hU,vertices_image,card_image_of_injective _ f.injective]
  exact occupied U (mem_powerset.mpr (filter_subset ..)) hc

/-- A genuine catalogue copy of the triangle cannot lie inside an embedded square. -/
theorem no_triangle_subset {n : ℕ} (f : Fin 4 ↪ Fin n) {K : Finset (E n)}
    (hK : K ∈ copies n triangle) : ¬ K ⊆ embedded f := by
  obtain ⟨g,rfl⟩ := (mem_copies ..).mp hK
  intro h
  have hthree : (triangle.image (relabel g)).card=3 :=
    (card_image_of_injective _ (Equivariance.relabel_injective g)).trans triangle_card
  have hv := occupied_of_subset f h hthree.ge
  rw [vertices_image,card_image_of_injective _ g.injective,triangle_vertices] at hv
  simp at hv

/-- For every selection of forced square edges, the actual sign average of a single
triangle insertion and all remaining baseline terms is zero. Here D contains the
root and the remaining baseline edges. The ambient triangle can meet outside vertices. -/
theorem single_triangle_pilots_zero {n : ℕ} (f : Fin 4 ↪ Fin n) {D K : Finset (E n)}
    (hD : D ⊆ embedded f) (hK : K ∈ copies n triangle) (e : E n) (he : e ∈ D) (heK : e ∈ K) :
    uniform (fun z => character (D.erase e) z * character (K.erase e) z) = 0 := by
  rw [single_copy_pilots D K e he heK,if_neg]
  intro hh
  exact no_triangle_subset f hK (hh ▸ hD)

/-- The diagonal sum in the genuine normalized moment expansion has coefficient
one half times the exact finite-palette probability of a proper coloring. -/
theorem diagonal_coefficient {n : ℕ} (f : Fin 4 ↪ Fin n) {H : Type*} [Fintype H]
    (A : RawExpansion.Copies (Fin n) H) (ord : H → ℕ) (i : H)
    (hi : embedded f ∈ A i) (ho : ord i=4) (q : ℕ) (hq : 0<q) (β : H → ℝ) :
    (∑ e : embedded f, normalizedTerm A (embedded f) ord q β (diagonal A (embedded f) i hi e)) =
      (1/2:ℝ)*properMass (embedded f) q*β i := by
  have hv : (edgeVertices (embedded f)).card=4 := by
    rw [embedded,vertices_image,card_image_of_injective _ f.injective,square_vertices]; decide
  have hc : (embedded f).card=4 := (card_image_of_injective _ (Equivariance.relabel_injective f)).trans square_card
  rw [actual_diagonal A (embedded f) ord i hi (ho.trans hv.symm) (by omega) q hq β,hc]
  norm_num

open LowDegrees DiagramMoments Hypercontractivity

theorem square_connected : (patternGraph square).Connected := by
  let G := patternGraph square
  have h01 : G.Adj 0 1 := ⟨ed(0,1),by decide,Or.inl rfl⟩
  have h12 : G.Adj 1 2 := ⟨ed(1,2),by decide,Or.inl rfl⟩
  have h03 : G.Adj 0 3 := ⟨ed(0,3),by decide,Or.inl rfl⟩
  have h (x : Fin 4) : G.Reachable 0 x := by
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- Without insertions the raw and clipped moments of each embedded four-cycle are exactly q⁻³. -/
theorem square_zero {n h q : ℕ} [NeZero q] (f : Fin 4 ↪ Fin n)
    (ord : Fin h → ℕ) (pat : (i : Fin h) → Finset (E (ord i))) :
    rawMoment ord pat q (embedded f) 0 = ((q:ℝ)^3)⁻¹ ∧
    clippedMoment ord pat (q:=q) (embedded f) 0 = ((q:ℝ)^3)⁻¹ := by
  have hi : embedded f ∈ copies n square := (mem_copies ..).mpr ⟨f,rfl⟩
  obtain ⟨iso⟩ := copy_iso square (fun x => by simp [square_vertices]) (embedded f) hi
  have hr := rank_of_core (embedded f) (iso.connected_iff.mp square_connected)
  have hv : (edgeVertices (embedded f)).card=4 := by
    rw [embedded,vertices_image,card_image_of_injective _ f.injective,square_vertices]; decide
  have hc : (embedded f).card=4 := (card_image_of_injective _ (Equivariance.relabel_injective f)).trans square_card
  rw [hv] at hr
  constructor
  · change DiagramMoments.avg _ = _
    rw [raw_zero,hc,hr]; norm_num
  · rw [clipped_zero,hc,hr]; norm_num

open RawExpansion

/-- At zero external count and zero surplus, a square does not have room
for two insertion roots, for any family with template order at least three. -/
theorem at_most_one_insertion {n : ℕ} (f : Fin 4 ↪ Fin n) {H : Type*}
    {A : Copies (Fin n) H} (ord : H → ℕ) (hord : ∀ i, 3 ≤ ord i)
    (d : Diagram A (embedded f)) (hw : externalCount d=0) (hs : surplus d ord=0) :
    (insertionRoots d).card ≤ 1 := by
  classical
  have hv : (edgeVertices (embedded f)).card=4 := by
    rw [embedded,vertices_image,card_image_of_injective _ f.injective,square_vertices]; decide
  have bound (e) (he : e ∈ insertionRoots d) : 2 ≤ choiceOrder ord (d e)-1 := by
    obtain ⟨_,hc⟩ := mem_filter.mp he
    cases ht : d e with
    | inl b => simp [ht] at hc
    | inr x =>
      change 2 ≤ ord x.1-1
      have := hord x.1
      omega
  have ht := sum_le_sum bound
  simp only [sum_const,nsmul_eq_mul] at ht
  simp only [Nat.cast_id] at ht
  unfold surplus at hs
  rw [hw,hv] at hs
  omega

/-- If all pilot multiplicities are even and only one copy is inserted, that
actual copy must be a subgraph of the observed edge set. Other edges may be forced. -/
theorem single_insert_subset {n : ℕ} {H : Type*} {A : Copies (Fin n) H} {F : Finset (E n)}
    (d : Diagram A F) (e : F) {i : H} {K : ↥((A i).filter (e.val ∈ ·))}
    (hi : d e = .inr ⟨i,K⟩) (hsole : ∀ j : F, j ≠ e → (d j).isRight = false)
    (heven : ∀ p, Even (RawExpansion.multiplicity d p)) : K.val ⊆ F := by
  classical
  intro p hp
  by_contra hF
  have hx (j : F) : p ≠ j.val := fun hh => hF (hh ▸ j.property)
  have hm : RawExpansion.multiplicity d p = 1 := by
    unfold RawExpansion.multiplicity
    rw [sum_eq_single e]
    · simp [hi,pilots,hp,hx e]
    · intro j _ hje
      have hn := hsole j hje
      cases hu : d j with
      | inl b => cases b <;> simp [pilots,hx j]
      | inr x => simp [hu] at hn
    · simp
  have he := heven p
  rw [hm] at he
  exact (by decide : ¬ Even 1) he

/-- Every surviving lower leading diagram on a square has no insertion at all.
Both the inclusion test and the parity test refer to the actual raw expansion. -/
theorem lower_no_insertion {n : ℕ} (f : Fin 4 ↪ Fin n) {H : Type*} [Fintype H]
    (A : Copies (Fin n) H) (ord : H → ℕ) (i : H)
    (htype : ∀ t, embedded f ∈ A t ↔ t=i)
    (hord : ∀ t K, K ∈ A t → ord t=(edgeVertices K).card)
    (hmin : ∀ t, 3 ≤ ord t) (hthree : ∀ t K, K ∈ A t → 3 ≤ K.card)
    (d : Diagram A (embedded f)) (hd : d ∈ leadingLower A (embedded f) ord i ((htype i).mpr rfl))
    (hp : ∀ p, Even (RawExpansion.multiplicity d p)) (e : embedded f) :
    (d e).isRight=false := by
  classical
  obtain ⟨hn,hw,hΔ⟩ := (mem_filter.mp hd).2
  have hone := at_most_one_insertion f ord hmin d hw hΔ
  cases he : d e with
  | inl b => rfl
  | inr x =>
    exfalso
    obtain ⟨t,K⟩ := x
    have heI : e ∈ insertionRoots d := by simp [insertionRoots,he]
    have hsole (j : embedded f) (hj : j ≠ e) : (d j).isRight=false := by
      by_contra hh
      have hjI : j ∈ insertionRoots d := by simpa [insertionRoots] using Bool.eq_true_of_not_eq_false hh
      exact hj (Finset.card_le_one.mp hone j hjI e heI)
    have hK := (mem_filter.mp K.property).1
    have hsub := single_insert_subset d e he hsole hp
    have hv := occupied_of_subset f hsub (hthree t _ hK)
    have hf : (edgeVertices (embedded f)).card=4 := by
      rw [embedded,vertices_image,card_image_of_injective _ f.injective,square_vertices]; decide
    rcases classify_zero_surplus d ord hord hw hΔ hp with hsmall|⟨g,u,J,hg,_,hJ,_,hb⟩
    · have h := hsmall e heI
      rw [he] at h
      change ord t < (edgeVertices (embedded f)).card at h
      rw [hord t _ hK,hv,hf] at h
      omega
    · have hJu := (mem_filter.mp J.property).1
      rw [hJ] at hJu
      obtain rfl := (htype u).mp hJu
      apply hn
      refine mem_image.mpr ⟨g,mem_univ _,?_⟩
      funext j
      by_cases hj : j=g
      · subst j
        rw [hg]
        simp [diagonal]
        exact Subtype.ext hJ.symm
      · simp [diagonal,hj,hb j hj]

/-- The lower leading sum in the actual finite-palette four-cycle row is
unchanged when all insertion parameters are set to zero. -/
theorem lower_sum_zero_params {n : ℕ} (f : Fin 4 ↪ Fin n) {H : Type*} [Fintype H]
    (A : Copies (Fin n) H) (ord : H → ℕ) (i : H)
    (htype : ∀ t, embedded f ∈ A t ↔ t=i)
    (hord : ∀ t K, K ∈ A t → ord t=(edgeVertices K).card)
    (hmin : ∀ t, 3 ≤ ord t) (hthree : ∀ t K, K ∈ A t → 3 ≤ K.card)
    (q : ℕ) (β : H → ℝ) :
    (∑ d ∈ leadingLower A (embedded f) ord i ((htype i).mpr rfl),
      normalizedTerm A (embedded f) ord q β d) =
    ∑ d ∈ leadingLower A (embedded f) ord i ((htype i).mpr rfl),
      normalizedTerm A (embedded f) ord q 0 d := by
  classical
  apply sum_congr rfl
  intro d hd
  by_cases hp : ∀ p, Even (RawExpansion.multiplicity d p)
  · have hh (c : Fin n → Fin q) : localFactor ord β d c = localFactor ord 0 d c := by
      apply prod_congr rfl
      intro e _
      have he := lower_no_insertion f A ord i htype hord hmin hthree d hd hp e
      cases heq : d e with
      | inl b => cases b <;> rfl
      | inr t => simp [heq] at he
    simp only [normalizedTerm,funext hh]
  · simp only [normalizedTerm,if_neg hp,mul_zero]

private theorem catalogue_order_ge (N : ℕ) (i : Fin (size N)) : 3 ≤ orders N i := by
  classical
  let S := templates N i
  obtain ⟨e,he⟩ := (eligible_rep (ordered N i)).1
  have ha : (patternGraph S).Adj e.val.1 e.val.2 := ⟨e,he,Or.inl rfl⟩
  have hpos := ha.degree_pos_left
  have hlt := (patternGraph S).degree_lt_card_verts e.val.1
  have hev := (eligible_rep (ordered N i)).2.2 e.val.1
  change Even ((patternGraph S).degree e.val.1) at hev
  change (patternGraph S).degree e.val.1 < Fintype.card (Fin (orders N i)) at hlt
  rw [Fintype.card_fin] at hlt
  obtain ⟨t,ht⟩ := hev
  omega

private theorem catalogue_card_ge {n N : ℕ} (i : Fin (size N)) (K : Finset (E n))
    (hK : K ∈ families (orders N) (templates N) n i) : 3 ≤ K.card := by
  classical
  obtain ⟨f,rfl⟩ := (mem_copies ..).mp hK
  rw [card_image_of_injective _ (Equivariance.relabel_injective f)]
  have he := eligible_rep (ordered N i)
  by_contra h
  obtain ⟨v,hv⟩ := LowDegrees.leaf_of_card_le_two (templates N i) he.1 (by omega)
  have hev := he.2.2 v
  change Even ((patternGraph (templates N i)).degree v) at hev
  rw [←Bridges.degree_eq_graph_degree] at hev
  rw [hv] at hev
  exact (by decide : ¬ Even 1) hev

theorem square_eligible : Eligible square := by
  refine ⟨card_pos.mp (by rw [square_card]; decide),square_connected,?_⟩
  have h : ∀ x : Fin 4, (square.filter fun e => x=e.val.1 ∨ x=e.val.2).card=2 := by decide
  intro x
  rw [←Bridges.degree_eq_graph_degree,degree_count,h]
  decide

/-- Every catalogue of order at least four has a row representing the four-cycle. -/
theorem square_row_exists {N : ℕ} (hN : 4≤N) :
    ∃ i : Fin (size N), orders N i=4 ∧ templates N i ∈ copies (orders N i) square := by
  let S : Pattern 4 := ⟨square,square_eligible⟩
  obtain ⟨c,⟨f⟩⟩ := represented hN S
  let j : ListOfTypes N := ⟨⟨4,by omega⟩,c⟩
  let i := (ordered N).symm j
  have hi : ordered N i=j := (ordered N).apply_symm_apply j
  refine ⟨i,by simp [orders,hi,j,order],?_⟩
  change representative (ordered N i) ∈ copies (order (ordered N i)) square
  rw [hi]
  exact (mem_copies ..).mpr ⟨f.toEquiv.toEmbedding,iso_image f⟩

private theorem sample_shape {N n : ℕ} (hn : N≤n) (i : Fin (size N))
    (hshape : templates N i ∈ copies (orders N i) square) :
    ∃ f : Fin 4 ↪ Fin n, sample N n i=embedded f := by
  obtain ⟨g,hg⟩ := (mem_copies ..).mp hshape
  obtain ⟨h,hh⟩ := (mem_copies ..).mp (sample_copy hn i)
  refine ⟨g.trans h,?_⟩
  rw [←hh,←hg,Equivariance.image_relabel_comp]
  rfl

private theorem combine_row {x b p L A B K M t u : ℝ}
    (hx : x = (1/2)*p*b + L+A) (hz : 1=L+B)
    (hA : |A|≤K*(t+u)) (hB : |B|≤K*(t+u))
    (he : |(b/2)*(p-1)|≤(2*M)*t) (hp : 0≤(2*M)*u) :
    |x-(1+b/2)|≤(2*M+2*K)*(t+u) := by
  apply abs_le.mpr
  constructor <;> linarith only [hx,hz,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hB).1,(abs_le.mp hB).2,hp]

set_option maxHeartbeats 1500000 in
/-- Explicit uniform error for the actual normalized raw square row, with the
catalogue's triangle and all other insertion parameters present. -/
theorem square_row_bound {N n q : ℕ} (hn : N≤n) (i : Fin (size N))
    (hshape : templates N i ∈ copies (orders N i) square) (hq : 0<q)
    (hratio : (n:ℝ)/(q:ℝ)^2≤1) (β : Fin (size N) → ℝ) (M : ℝ)
    (hM : 1≤M) (hb : ∀ j, |β j|≤M) :
    |(q:ℝ)^3*rawMoment (orders N) (templates N) q (sample N n i) β -
      (1+β i/2)| ≤
      (2*M + 2*((4*N+1:ℕ):ℝ)*(countFactor (size N) N 4*M^4))*(1/(q:ℝ)+n/(q:ℝ)^2) := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let S := sample N n i
  let A := families (orders N) (templates N) n
  obtain ⟨f,hf⟩ := sample_shape hn i hshape
  change S=embedded f at hf
  have hv : (edgeVertices S).card=4 := by
    rw [hf,embedded,vertices_image,card_image_of_injective _ f.injective,square_vertices]; decide
  have hc : S.card=4 := by rw [hf,embedded,card_image_of_injective _ (Equivariance.relabel_injective f),square_card]
  have htype : ∀ t, S ∈ A t ↔ t=i := sample_unique hn i
  have hi := (htype i).mpr rfl
  have hs : Spans (orders N) (templates N) := fun j => spans (ordered N j)
  have ho := copy_order (orders N) (templates N) hs hi
  have hzero : rawMoment (orders N) (templates N) q S 0=((q:ℝ)^3)⁻¹ := by
    rw [hf]; exact (square_zero f ..).1
  have hlow : (∑ d ∈ leadingLower A S (orders N) i hi, normalizedTerm A S (orders N) q β d) =
      ∑ d ∈ leadingLower A S (orders N) i hi, normalizedTerm A S (orders N) q 0 d := by
    revert hi htype
    rw [hf]
    intro htype hi
    exact lower_sum_zero_params f A (orders N) i htype (fun _ _ hk => copy_order _ _ hs hk)
      (catalogue_order_ge N) catalogue_card_ge q β
  have Aβ := row_identity A S (orders N) i hi ho (by omega) q hq β
  have A0 := row_identity A S (orders N) i hi ho (by omega) q hq 0
  have hrem (x : Fin (size N) → ℝ) (hx : ∀ j, |x j|≤M) :=
    remainder_bound (orders N) (templates N) S hs (card_pos.mp (by omega)) N
      (fun j => (order_bounds N j).2) (fun j => (order_bounds N j).1.trans' (by decide))
      i hi (CatalogueCalibration.sample_rank hn i) q hq hratio x M hM hx
  have Erβ := hrem β hb
  have Er0 := hrem 0 (fun _ => by simp; linarith)
  change (q:ℝ)^((edgeVertices S).card-1)*rawMoment _ _ q S β = _ at Aβ
  change (q:ℝ)^((edgeVertices S).card-1)*rawMoment _ _ q S 0 = _ at A0
  rw [hlow] at Aβ
  rw [hzero] at A0
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  simp only [hc] at Erβ Er0
  simp only [hc,hv,Pi.zero_apply,mul_zero,zero_add] at Aβ A0
  norm_num [hqR.ne'] at Aβ A0
  have hp := properMass_bounds S q hq
  rw [hc] at hp
  have herr : |(β i/2)*(properMass S q-1)| ≤ 2*M*(1/(q:ℝ)) := by
    rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonpos (by linarith only [hp.2] : properMass S q-1≤0)]
    have hL : -(properMass S q-1) ≤ 4/(q:ℝ) := by norm_num at hp; linarith only [hp.1]
    calc
      _ ≤ (M/2)*(4/(q:ℝ)) := mul_le_mul (div_le_div_of_nonneg_right (hb i) (by norm_num)) hL (by linarith only [hp.2]) (by linarith only [hM])
      _ = _ := by ring
  have hnR : (0:ℝ) ≤ (n:ℝ)/(q:ℝ)^2 := by positivity
  have hpos := mul_nonneg (by linarith only [hM] : 0≤2*M) hnR
  simpa only [mul_assoc] using combine_row Aβ A0 Erβ Er0 herr hpos

open scoped Topology Classical
open Filter

private theorem scaled_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * Real.exp (-(n:ℝ)^δ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/δ) 1 (by norm_num)).comp
    ((tendsto_rpow_atTop hδ).comp hn)
  apply h.congr'
  filter_upwards with n
  change ((n:ℝ)^δ)^(3/δ) * Real.exp (-1*((n:ℝ)^δ)) = _
  rw [←Real.rpow_mul (by positivity),show δ*(3/δ) = 3 by field_simp]
  simp

/-- The normalized clipped moment converges to its claimed four-cycle row for any bounded sequence of parameters. -/
theorem square_row_limit {N : ℕ} (i : Fin (size N))
    (hv : orders N i=4) (hshape : templates N i ∈ copies (orders N i) square)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n))
    (β : ℕ → Fin (size N) → ℝ) (M : ℝ) (hM : 1≤M)
    (hb : ∀ᶠ n in atTop, ∀ j, |β n j| ≤ M) :
    Tendsto (fun n => normalized (orders N) (templates N) (k n/2) (sample N n) (β n) i -
      (1+β n i/2)) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := (mem_copies ..).mp hshape
  have he : (templates N i).card=4 := by
    rw [←hg,card_image_of_injective _ (Equivariance.relabel_injective g),square_card]
  let q (n : ℕ) := k n / 2
  let ell := max 1 (N^2)
  let δ : ℝ := (2*(ell:ℝ))⁻¹
  have hδ : 0<δ := by have h : 1≤ell := le_max_left ..; dsimp [δ]; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n => (q n:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (by linarith : 0 < 1/2+3*ε/4)).comp hn)
    filter_upwards [Regime.palette hε,hk] with n hp hh
    exact (hp _ hh).2.2.1
  have hsmall := (hq.inv_tendsto_atTop).add (Regime.external_ratio_tends_zero hε k hk)
  let K := 2*M+2*((4*N+1:ℕ):ℝ)*(countFactor (size N) N 4*M^4)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^3*Real.exp (-(n:ℝ)^δ) +
      K*(1/(q n:ℝ)+(n:ℝ)/(q n:ℝ)^2)) atTop (𝓝 0) := by
    simpa [q,one_div] using (scaled_tail hδ).add (hsmall.const_mul K)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ ht
  have hclip := actual_clipping_uniform (orders N) (templates N) (fun j => (order_bounds N j).1)
    ell (le_max_left ..) (fun j => (edge_bound N j).trans (le_max_right ..)) (by linarith : 0≤M)
  have hρ := Regime.external_ratio_tends_zero hε k hk
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4
  filter_upwards [Regime.palette hε,hk,hclip,hρ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hb,hlog,eventually_ge_atTop N] with n hp hi hc hr hβ hl hN
  have hqp := (hp _ hi).1
  have hqR : (0:ℝ)<q n := by exact_mod_cast hqp
  have hnq : n ≤ (q n)^2 := by
    have := (div_le_iff₀ (pow_pos hqR 2)).mp hr.le
    exact_mod_cast (by simpa using this : (n:ℝ)≤(q n:ℝ)^2)
  change 4 ≤ Real.log n at hl
  have hlen : ((sample N n i).card:ℝ)≤(Real.log n)^2 := by
    rw [sample_card hN i,he]; norm_num; nlinarith [sq_nonneg (Real.log n-4)]
  have hc' := hc (q n) hnq (β n) hβ (sample N n i) hlen
  have hcoef : (q n:ℝ)^3 ≤ (n:ℝ)^3 :=
    pow_le_pow_left₀ hqR.le (by exact_mod_cast (hp _ hi).2.2.2.1) _
  have hrow := square_row_bound hN i hshape hqp hr.le (β n) M hM hβ
  simp only [normalized,hv, Nat.reduceSub]
  let C := clippedMoment (orders N) (templates N) (q:=q n) (sample N n i) (β n)
  let R := rawMoment (orders N) (templates N) (q n) (sample N n i) (β n)
  change |(q n:ℝ)^3*C - _| ≤ _
  apply (abs_sub_le _ ((q n:ℝ)^3*R) _).trans
  apply add_le_add _ hrow
  rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hqR.le 3),abs_sub_comm]
  exact mul_le_mul hcoef hc' (abs_nonneg _) (by positivity)

/-- Every bounded choice of exactly calibrated coefficients has square coordinate tending to minus two. -/
theorem calibrated_square_limit {N : ℕ} (i : Fin (size N))
    (hv : orders N i=4) (hshape : templates N i ∈ copies (orders N i) square)
    {ε : ℝ} (hε : 0<ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n))
    (β : ℕ → Fin (size N) → ℝ) (M : ℝ) (hM : 1≤M) (hb : ∀ᶠ n in atTop, ∀ j, |β n j|≤M)
    (hcal : ∀ᶠ n in atTop, normalized (orders N) (templates N) (k n/2) (sample N n) (β n)=0) :
    Tendsto (fun n => β n i) atTop (𝓝 (-2:ℝ)) := by
  have h := square_row_limit i hv hshape hε k hk β M hM hb
  have hh := h.const_mul (-2:ℝ) |>.add (tendsto_const_nhds (x:=(-2:ℝ)))
  have hlim : Tendsto (fun n => (-2:ℝ)*(normalized (orders N) (templates N) (k n/2)
      (sample N n) (β n) i-(1+β n i/2))-2) atTop (𝓝 (-2:ℝ)) := by
    simpa only [mul_zero,zero_add,sub_eq_add_neg] using hh
  apply hlim.congr'
  filter_upwards [hcal] with n hn
  simp only [hn,Pi.zero_apply]
  ring
/-- A sequence of the paper's simultaneous exact calibration vectors exists and
its four-cycle coordinate converges. The hypotheses mention only the color regime. -/
theorem exact_calibration_with_square {N : ℕ} (hN : 4≤N)
    {ε : ℝ} (hε : 0<ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n)) :
    ∃ (i : Fin (size N)) (β : ℕ → Calibration.Params (size N)),
      orders N i=4 ∧ (templates N i ∈ copies (orders N i) square) ∧
      (∀ᶠ n in atTop, normalized (orders N) (templates N) (k n/2) (sample N n) (β n)=0) ∧
      Tendsto (fun n => β n i) atTop (𝓝 (-2:ℝ)) := by
  obtain ⟨i,hi,he⟩ := square_row_exists hN
  obtain ⟨R,hR,hcal⟩ := CatalogueCalibration.calibrate N hε
  let P (n : ℕ) (x : Calibration.Params (size N)) :=
    x ∈ Set.Icc (-R) R ∧ normalized (orders N) (templates N) (k n/2) (sample N n) x = 0
  let β (n : ℕ) : Calibration.Params (size N) :=
    if h : ∃ x, P n x then h.choose else 0
  have hp : ∀ᶠ n in atTop, P n (β n) := by
    filter_upwards [hcal,hk] with n hz hn
    have h : ∃ x, P n x := hz _ hn
    simpa only [β,dif_pos h] using h.choose_spec
  have hz := hp.mono fun _ h => h.2
  refine ⟨i,β,hi,he,hz,calibrated_square_limit i hi he hε k hk β
    (1+∑ j,R j) (by linarith [Finset.sum_nonneg (s:=Finset.univ) fun j _ => (hR j).le]) ?_ hz⟩
  filter_upwards [hp] with n hn
  intro j
  have h1 := hn.1.1 j
  have h2 := hn.1.2 j
  change -(R j) ≤ β n j at h1
  have hu := Finset.single_le_sum (s:=Finset.univ) (f:=R) (fun t _ => (hR t).le) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩


end PlantedColoring.CycleCalibration
