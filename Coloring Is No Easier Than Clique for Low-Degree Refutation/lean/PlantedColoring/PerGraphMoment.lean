import PlantedColoring.Components

import PlantedColoring.ComponentCatalogue

import PlantedColoring.Hypercontractivity

import PlantedColoring.MomentInversion

import PlantedColoring.BlockBounds

import PlantedColoring.GraphCount

import PlantedColoring.CumulantBound

import PlantedColoring.Regime

/-! Per-graph bound from the actual connected-component cumulants, exact small
calibration, the clipping error and terminal switching. -/
noncomputable section
open scoped Classical BigOperators
namespace PlantedColoring.PerGraphMoment
open PlantedColoring.DiagramMoments PlantedColoring.RawExpansion PlantedColoring.MomentInversion
open GraphLaw (Edge)
open Components (Index part)
open LeadingPatterns (edgeVertices)
open Hypercontractivity (rawMoment)
open MomentMap (families clippedMoment)
variable {n r q : ℕ} (order : Fin r → ℕ)
    (pattern : (t : Fin r) → Finset (Edge (Fin (order t)))) (β : Fin r → ℝ)
    (F : Finset (Edge (Fin n)))

abbrev Sample (n q : ℕ) := (Fin n → Fin q) × Fourier.Cube (Edge (Fin n))

def piece (i : Index F) (x : Sample n q) : ℝ :=
  ∏ e ∈ part F i, GraphLaw.raw x.1 x.2 order (families order pattern n) β e

def edges (B : Finset (Index F)) : ℕ := ∑ i ∈ B, (part F i).card
def verts (B : Finset (Index F)) : ℕ := ∑ i ∈ B, (edgeVertices (part F i)).card

def partitionSum {J : Type*} [Fintype J] (u : Finset J → ℝ) :=
  ∑ π : Partition J, ∏ B ∈ π.parts, u B

/-- The dependence between original connected components is accounted for by the genuine cumulant. -/
theorem raw_partition [NeZero q] :
    rawMoment order pattern q F β =
      partitionSum (fun B : Finset (Index F) => joint (fun i : B => piece order pattern β F i.val (q := q))) := by
  have h := joint_moment_inversion (piece order pattern β F (q := q))
  simpa only [partitionSum, piece, Components.partition_product, rawMoment, avg] using h

private theorem joint_unique {I A : Type*} [Fintype I] [Unique I] [Fintype A] (Y : I → A → ℝ) :
    joint Y = avg (Y default) := by
  have parts (π : Partition I) : π.parts = {Finset.univ} := by
    ext b
    rw [Finset.mem_singleton]
    constructor
    · intro hb
      obtain ⟨i,hi⟩ := π.nonempty_of_mem_parts hb
      exact Finset.eq_univ_of_forall (fun j => (Subsingleton.elim i j) ▸ hi)
    · rintro rfl
      have hb := π.part_mem.2 (Finset.mem_univ (default : I))
      have hfull : π.part default = Finset.univ := Finset.eq_univ_of_forall
        (fun j => (Subsingleton.elim default j) ▸ π.mem_part (Finset.mem_univ default))
      rwa [hfull] at hb
  let _ : Subsingleton (Partition I) := ⟨fun π ρ => Finpartition.ext ((parts π).trans (parts ρ).symm)⟩
  let _ : Unique (Partition I) := uniqueOfSubsingleton (Classical.arbitrary _)
  simp [joint,cumulant,parts]

private theorem singleton_block [NeZero q] (i : Index F) :
    joint (fun j : ({i} : Finset (Index F)) => piece order pattern β F j.val (q := q)) =
      rawMoment order pattern q (part F i) β := by
  let _ : Unique (↥({i} : Finset (Index F))) := uniqueOfSubsingleton ⟨i,by simp⟩
  simp only [joint_unique, piece, rawMoment, avg, show (default : ↥({i} : Finset (Index F))).val = i
    from Finset.mem_singleton.mp (default : ↥({i} : Finset (Index F))).property]

private theorem block_log_bound {C d D s b q : ℕ} {L ε : ℝ}
    (hc : 1 ≤ C) (hd : 1 ≤ d) (hD : d ≤ D) (hq : 0 < q)
    (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hQ : (1/2+3*ε/4)*L ≤ Real.log q) (hupper : Real.log q ≤ L)
    (hblock : 2 ≤ b ∨ (b = 1 ∧ 4 ≤ ε*(s:ℝ))) :
    ((C*d : ℕ):ℝ)^(C*d) * ((q:ℝ)^2/(q:ℝ)^(s+b)) ≤
    Real.exp ((d:ℝ)*((C:ℝ)*Real.log ((C:ℝ)*D)) - (s:ℝ)*((1+ε)*L/2)) := by
  have hc' : (0:ℝ) < C := by exact_mod_cast hc
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hx := BlockBounds.block_exponent s b hL he hQ hupper hblock
  have hp (a : ℕ) : Real.exp ((a:ℝ)*Real.log q) = (q:ℝ)^a := by
    rw [← Real.log_pow,Real.exp_log (pow_pos hq' _)]
  have hcD : Real.log ((C:ℝ)*d) ≤ Real.log ((C:ℝ)*D) :=
    Real.log_le_log (mul_pos hc' hd') (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hc'.le)
  calc
    _ = Real.exp (((C:ℝ)*d)*Real.log ((C:ℝ)*d) +
      (2-(b:ℝ)-(s:ℝ))*Real.log q) := by
      rw [Real.exp_add]
      have hpow := Real.log_pow ((C*d : ℕ) : ℝ) (C*d)
      have hne : (0:ℝ) < ((C*d : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hc hd
      have hpow' := Real.exp_log (pow_pos hne (C*d))
      rw [hpow] at hpow'
      have hsub : (2-(b:ℝ)-(s:ℝ))*Real.log q =
          ((2:ℕ):ℝ)*Real.log q-((s+b:ℕ):ℝ)*Real.log q := by push_cast; ring
      rw [hsub, Real.exp_sub, hp, hp]
      simpa only [Nat.cast_mul] using congrArg (fun y => y * ((q:ℝ)^2/(q:ℝ)^(s+b))) hpow'.symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hcD (mul_pos hc' hd').le]

/-- A finite per-graph bound. The three inputs to the section-five argument are the
actual cumulant bound for each family of components, the calibrated clipped small
components, and uniform control of the raw/clipped difference for subgraphs. -/
theorem pointwise [NeZero q] (C cut : ℕ) {ε δ : ℝ}
    (hF : F.Nonempty) (hn : 0 < n) (hC : 1 ≤ C) (hε : 0 < ε)
    (hQ : (1/2+3*ε/4)*Real.log n ≤ Real.log q) (hupper : Real.log q ≤ Real.log n)
    (hcut : 4 ≤ ε*((cut+1:ℕ):ℝ))
    (hcum : ∀ B : Finset (Index F), B.Nonempty →
      |joint (fun j : B => piece order pattern β F j.val (q := q))| ≤
        ((C*edges F B : ℕ):ℝ)^(C*edges F B) *
          ((q:ℝ)^2/(q:ℝ)^(verts F B+B.card)))
    (hcal : (∀ v, Even (Switching.degree (GraphLaw.endpoints F) v)) →
      ∀ i : Index F, (edgeVertices (part F i)).card ≤ cut → clippedMoment order pattern (q := q) (part F i) β = 0)
    (hclip : ∀ S : Finset (Edge (Fin n)), S.card ≤ F.card →
      |rawMoment order pattern q S β - clippedMoment order pattern (q := q) S β| ≤ δ)
    (hδ : δ ≤ Real.exp (-(1+ε)*((edgeVertices F).card:ℝ)*Real.log n/2)) :
    |Fourier.moment (GraphLaw.planted q order (families order pattern n) β) F| ≤
      Real.exp (((C:ℝ)+2)*(F.card:ℝ)*Real.log (((C:ℝ)+2)*F.card) -
        (1+ε)*((edgeVertices F).card:ℝ)*Real.log n/2) := by
  rw [GraphLaw.planted_moment]
  split
  next yes =>
    change |clippedMoment order pattern (q := q) F β| ≤ _
    obtain ⟨e,heF⟩ := hF
    let _ : Nonempty (Index F) := ⟨⟨_,Finset.mem_image_of_mem _ heF⟩⟩
    let a := (1+ε)*Real.log n/2
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hd : 1 ≤ F.card := Finset.card_pos.mpr ⟨e,heF⟩
    have hCD : 1 ≤ (C:ℝ)*F.card := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hC) (by exact_mod_cast hd)
    have hed (B : Finset (Index F)) : edges F B ≤ F.card := by
      rw [← Components.edge_count F]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    have hve (B : Finset (Index F)) : verts F B ≤ (edgeVertices F).card := by
      rw [← Components.vertex_count F]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    have hB (B : Finset (Index F)) (hB : B.Nonempty) :
        |joint (fun j : B => piece order pattern β F j.val (q := q))| ≤
        Real.exp ((edges F B:ℝ)*((C:ℝ)*Real.log ((C:ℝ)*F.card)) - (verts F B:ℝ)*a) := by
      have hdB : 1 ≤ edges F B := by
        obtain ⟨i,hi⟩ := hB
        exact (Finset.card_pos.mpr (Components.part_nonempty F i)).trans_le
          (Finset.single_le_sum (f := fun i => (part F i).card) (fun _ _ => Nat.zero_le _) hi)
      by_cases small : B.card = 1 ∧ verts F B ≤ cut
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp small.1
        have hi : (edgeVertices (part F i)).card ≤ cut := by simpa [verts] using small.2
        rw [singleton_block]
        have hb := hclip (part F i) (by simpa [edges] using hed {i})
        rw [hcal yes i hi, sub_zero] at hb
        refine hb.trans (hδ.trans (Real.exp_le_exp.mpr ?_))
        have hs : (verts F {i}:ℝ) ≤ (edgeVertices F).card := by exact_mod_cast hve {i}
        have hg : 0 ≤ (edges F {i}:ℝ)*((C:ℝ)*Real.log ((C:ℝ)*F.card)) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hCD))
        dsimp [a] at *
        nlinarith [mul_le_mul_of_nonneg_right hs ha]
      · have group : 2 ≤ B.card ∨ (B.card = 1 ∧ 4 ≤ ε*(verts F B:ℝ)) := by
          by_cases many : 2 ≤ B.card
          · exact Or.inl many
          · have hone : B.card = 1 := by have := Finset.card_pos.mpr hB; omega
            have hbig : cut+1 ≤ verts F B := by omega
            exact Or.inr ⟨hone,hcut.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbig) hε.le)⟩
        exact (hcum B hB).trans (block_log_bound hC hdB (hed B) (Nat.pos_of_ne_zero (NeZero.ne q))
          hL hε.le hQ hupper group)
    have hraw := BlockBounds.partition_bound (fun i : Index F => (part F i).card)
      (fun i : Index F => (edgeVertices (part F i)).card) F.card (edgeVertices F).card
      (fun i => Finset.card_pos.mpr (Components.part_nonempty F i)) (Components.edge_count F)
      (Components.vertex_count F) (fun B => joint (fun j : B => piece order pattern β F j.val (q := q)))
      (C := (C:ℝ)) (a := a) (by exact_mod_cast hC) (fun B h => by simpa [edges,verts] using hB B h)
    change |partitionSum _| ≤ _ at hraw
    rw [← raw_partition order pattern β F] at hraw
    have he := hclip F (le_refl _)
    have sum : |clippedMoment order pattern (q := q) F β| ≤ |rawMoment order pattern q F β| + δ :=
      calc
        _ = |rawMoment order pattern q F β - (rawMoment order pattern q F β - clippedMoment order pattern (q := q) F β)| := by congr 1; ring
        _ ≤ _ := (abs_sub ..).trans (add_le_add (le_refl _) he)
    let v : ℝ := (edgeVertices F).card
    let d : ℝ := F.card
    let c : ℝ := C
    have hd' : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
    have hc' : 1 ≤ c := by dsimp [c]; exact_mod_cast hC
    have hcd : 1 ≤ (c+1)*d := by nlinarith
    have hδ' : δ ≤ Real.exp ((c+1)*d*Real.log ((c+1)*d)-v*a) :=
      hδ.trans (Real.exp_le_exp.mpr (by dsimp [c,d,v,a]; nlinarith [mul_nonneg (by linarith : 0 ≤ (c+1)*d) (Real.log_nonneg hcd)]))
    refine sum.trans ((add_le_add hraw hδ').trans ?_)
    change Real.exp ((c+1)*d*Real.log ((c+1)*d)-v*a) + _ ≤ _
    have twice (x : ℝ) : Real.exp x + Real.exp x = Real.exp (Real.log 2 + x) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]; ring
    rw [twice]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ (c+2)*d by nlinarith)
    have hmono := Real.log_le_log (by linarith : 0 < (c+1)*d) (show (c+1)*d ≤ (c+2)*d by nlinarith)
    change _ ≤ (c+2)*d*Real.log ((c+2)*d) - (1+ε)*v*Real.log n/2
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ (c+1)*d),
      mul_le_mul_of_nonneg_right hd' ((Real.log_nonneg (by nlinarith : 1 ≤ (c+2)*d)))]
  next => exact (abs_zero.le.trans (Real.exp_pos _).le)

private theorem joint_irrel {J A : Type*} (i j : Fintype J) (a b : Fintype A) {Y Z : J → A → ℝ}
    (h : Y = Z) : @joint J A i a Y = @joint J A j b Z := by
  rw [Subsingleton.elim i j,Subsingleton.elim a b,h]

private theorem actual_block [NeZero q] (M L : ℕ) (hM : 1 ≤ M) (hβ : ∀ t, |β t| ≤ (M:ℝ))
    (ho : ∀ t, 1 ≤ order t) (ho' : ∀ t, order t ≤ L) (hs : PatternCount.Spans order pattern)
    (hc : ∀ t, (LowDegrees.patternGraph (pattern t)).Connected)
    (he : ∀ t x, Even (Switching.degree (GraphLaw.endpoints (pattern t)) x))
    (hn : 0 < n) (hnq : n ≤ q^2) (B : Finset (Index F)) (hB : B.Nonempty) :
    let C := (r+L+5)+M+4
    |joint (fun j : B => piece order pattern β F j.val (q := q))| ≤
      ((C*edges F B : ℕ):ℝ)^(C*edges F B) * ((q:ℝ)^2/(q:ℝ)^(verts F B+B.card)) := by
  let _ : Nonempty B := hB.to_subtype
  let S := fun j : B => part F j.val
  have ne (j : B) : (S j).Nonempty := Components.part_nonempty F j.val
  have dis (j k : B) (h : j ≠ k) : Disjoint (edgeVertices (S j)) (edgeVertices (S k)) :=
    Components.disjoint_parts F (fun hh => h (Subtype.ext hh))
  let anchor (j : B) := (ne j).choose.val.1
  have trans (j : B) (e : S j) :
      (equalGraph (fun _ : S j => true) (fun e => e.val.val.1) (fun e => e.val.val.2)).Reachable
        (anchor j) e.val.val.1 := by
    rw [DiagramConnectivity.equalGraph_true_eq_patternGraph]
    exact Components.connected_part F j.val (Finset.mem_biUnion.mpr ⟨_,(ne j).choose_spec,by simp [anchor]⟩)
      (Finset.mem_biUnion.mpr ⟨_,e.property, by simp⟩)
  have hyp := CumulantBound.actual_cumulant_bound order pattern S β M L hM hβ ho ho' hs hc he hn hnq ne dis anchor trans
  have hd : (CumulantBound.roots S).card = edges F B := by
    unfold CumulantBound.roots
    rw [Finset.card_biUnion]
    · exact Finset.sum_coe_sort B (fun j => (part F j).card)
    · intro j _ k _ h
      apply Finset.disjoint_left.mpr
      intro e hj hk
      exact Finset.disjoint_left.mp (dis j k h) (Finset.mem_biUnion.mpr ⟨e,hj,Finset.mem_insert_self ..⟩)
        (Finset.mem_biUnion.mpr ⟨e,hk,Finset.mem_insert_self ..⟩)
  have hv : (edgeVertices (CumulantBound.roots S)).card = verts F B := by
    rw [CumulantBound.roots_vertices, Finset.card_biUnion (fun j _ k _ h => dis j k h)]
    exact Finset.sum_coe_sort B (fun j => (edgeVertices (part F j)).card)
  simp only [hd,hv,Fintype.card_coe] at hyp
  exact le_trans (le_of_eq (congrArg abs (joint_irrel _ _ _ _ (Y := fun j : B => piece order pattern β F j.val (q := q))
    (Z := fun j (x : (Fin n → Fin q) × Fourier.Cube (Edge (Fin n))) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 order (families order pattern n) β e) rfl))) hyp

open Filter
/-- One threshold and one exponent constant work simultaneously for every admissible palette,
every parameter vector in the bounded box which calibrates the small components, and every
nonempty graph up to the allowed input degree. This has the form used by the Fourier energy bound. -/
theorem uniform {D : ℕ → ℕ} (hD : DegreeBound.admissible D) {ε : ℝ} (hε : 0 < ε)
    (M L cut ell : ℕ) (hM : 1 ≤ M) (hell : 1 ≤ ell) (hcut : 4 ≤ ε*((cut+1:ℕ):ℝ))
    (ho : ∀ t, 2 ≤ order t) (ho' : ∀ t, order t ≤ L)
    (hdeg : ∀ t, (pattern t).card ≤ ell) (hs : PatternCount.Spans order pattern)
    (hc : ∀ t, (LowDegrees.patternGraph (pattern t)).Connected)
    (he : ∀ t x, Even (Switching.degree (GraphLaw.endpoints (pattern t)) x)) :
    let A : ℝ := (((r+L+5)+M+4 : ℕ):ℝ) + 2
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Regime.inRange ε n k → ∀ [NeZero (k/2)] (β : Fin r → ℝ),
      (∀ t, |β t| ≤ (M:ℝ)) → ∀ F ∈ Fourier.nonconstantFamily (E := Edge (Fin n)) (D n),
      ((∀ v, Even (Switching.degree (GraphLaw.endpoints F) v)) → ∀ i : Index F,
        (edgeVertices (part F i)).card ≤ cut →
          clippedMoment order pattern (q := k/2) (part F i) β = 0) →
      |Fourier.moment (GraphLaw.planted (k/2) order (families order pattern n) β) F| ≤
        Real.exp (A*(F.card:ℝ)*Real.log (A*F.card) -
          (1+ε)*((GraphCount.vertices F).card:ℝ)*DegreeBound.logSize n/2) := by
  let η := (2*(ell:ℝ))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [Hypercontractivity.actual_clipping_uniform order pattern ho ell hell hdeg (B := (M:ℝ))
    (by positivity), BlockBounds.clipping_below_penalty hη hε, Regime.palette hε,
    DegreeBound.degree_le_log_sq hD, eventually_ge_atTop 1] with n hclip hpen hpal hdegree hn
  intro k hk inst β hβ F hF hcal
  obtain ⟨hq,h2,hlo,hup,hratio⟩ := hpal k hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < (k/2 : ℕ) := by exact_mod_cast hq
  have hQ := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hlo
  rw [Real.log_rpow hn'] at hQ
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnq : n ≤ (k/2)^2 := by
    have hR := Real.rpow_le_rpow_of_exponent_le hn1 (show (1/2 : ℝ) ≤ 1/2+3*ε/4 by linarith)
    rw [← Real.sqrt_eq_rpow] at hR
    have hsq := Real.sq_sqrt hn'.le
    have hle := hR.trans hlo
    exact_mod_cast (show (n:ℝ) ≤ ((k/2:ℕ):ℝ)^2 by nlinarith [Real.sqrt_nonneg (n:ℝ)])
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hF
  have hcard : F.card ≤ D n := (Finset.mem_filter.mp hmem).2
  have hd : (F.card:ℝ) ≤ (Real.log n)^2 := (by exact_mod_cast hcard : (F.card:ℝ) ≤ D n).trans hdegree
  have hv := PatternCount.original_vertices_le F
  have hp := hpen (edgeVertices F).card (by
    have h := (by exact_mod_cast hv : ((edgeVertices F).card:ℝ) ≤ 2*F.card)
    linarith)
  exact pointwise order pattern β F _ cut (Finset.nonempty_iff_ne_empty.mpr hne) hn (by omega) hε
    (by simpa [mul_comm] using hQ) (Real.log_le_log hq' (by exact_mod_cast hup)) hcut
    (actual_block order pattern β F M L hM hβ (fun t => (ho t).trans' (by decide)) ho' hs hc he hn hnq)
    hcal (fun S hS => hclip _ hnq β hβ S ((by exact_mod_cast hS : (S.card:ℝ) ≤ F.card).trans hd)) hp

/-- The full per-graph input of the Fourier energy theorem for the concrete catalogue.
A single constant covers every sufficiently large n, every k in the prescribed
range, and all calibrated parameters in the same fixed box. -/
theorem catalogue_estimate {ε : ℝ} (hε : 0 < ε) (cut : ℕ)
    (hcut : 4 ≤ ε*((cut+1:ℕ):ℝ)) (R : Calibration.Params (Catalogue.size cut))
    (_hR : ∀ i, 0 < R i) (D : ℕ → ℕ) (hD : DegreeBound.admissible D) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Regime.inRange ε n k →
      ∀ [NeZero (k/2)] (β : Calibration.Params (Catalogue.size cut)), β ∈ Set.Icc (-R) R →
      MomentMap.normalized (Catalogue.orders cut) (Catalogue.templates cut) (k/2) (Catalogue.sample cut n) β = 0 →
      ∀ F ∈ Fourier.nonconstantFamily (E := Edge (Fin n)) (D n),
      |Fourier.moment (GraphLaw.planted (k/2) (Catalogue.orders cut)
        (families (Catalogue.orders cut) (Catalogue.templates cut) n) β) F| ≤
        Real.exp (A*(F.card:ℝ)*Real.log (A*F.card) -
          (1+ε)*((GraphCount.vertices F).card:ℝ)*DegreeBound.logSize n/2) := by
  let M := Finset.univ.sup (fun i => ⌈R i⌉₊) + 1
  let L := cut
  let ell := max 1 (cut^2)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hs : PatternCount.Spans (Catalogue.orders cut) (Catalogue.templates cut) :=
    fun i x => Catalogue.spans (Catalogue.ordered cut i) x
  have he (i : Fin (Catalogue.size cut)) (v : Fin (Catalogue.orders cut i)) :
      Even (Switching.degree (GraphLaw.endpoints (Catalogue.templates cut i)) v) := by
    rw [Bridges.degree_eq_graph_degree]
    exact (Catalogue.eligible_rep (Catalogue.ordered cut i)).2.2 v
  have hh := uniform (Catalogue.orders cut) (Catalogue.templates cut) hD hε M L cut ell hM
    (le_max_left ..) hcut (fun t => (Catalogue.order_bounds cut t).1)
    (fun t => (Catalogue.order_bounds cut t).2)
    (fun t => (Catalogue.edge_bound cut t).trans (le_max_right ..)) hs
    (fun t => (Catalogue.eligible_rep (Catalogue.ordered cut t)).2.1) he
  refine ⟨(((Catalogue.size cut+L+5)+M+4 : ℕ):ℝ)+2,by linarith [Nat.cast_nonneg (α := ℝ) (Catalogue.size cut+L+5+M+4)],?_⟩
  filter_upwards [hh, eventually_ge_atTop cut] with n hn hncut
  intro k hk inst β hb hz F hF
  have hβ : ∀ t, |β t| ≤ (M:ℝ) := by
    intro t
    have ht : R t ≤ (M:ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((Finset.le_sup (f := fun i => ⌈R i⌉₊) (Finset.mem_univ t)).trans
        (Nat.le_succ _)))
    exact (abs_le.mpr ⟨hb.1 t,hb.2 t⟩).trans ht
  exact hn k hk β hβ F hF (fun hall i hi => ComponentCatalogue.small_component_zero hncut β hz F i hall hi)

end PlantedColoring.PerGraphMoment
