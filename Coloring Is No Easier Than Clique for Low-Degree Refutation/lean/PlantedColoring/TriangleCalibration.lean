import PlantedColoring.CatalogueCalibration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic

/-! At zero insertion parameters, only monochromatic components survive the
pilot-sign average. The triangle then has signed moment exactly -1/q². -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace PlantedColoring.TriangleCalibration
open Fourier GraphLaw DiagramMoments MomentMap Hypercontractivity LowDegrees

private theorem avg_iterated {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun p : A × B => f p.1 p.2) = avg (fun a => avg (f a)) := by
  simp [avg,Fintype.sum_prod_type,Fintype.card_prod,div_eq_mul_inv,Finset.sum_mul,
    Finset.mul_sum,mul_left_comm,mul_comm]

variable {V H : Type*} [Fintype V] [LinearOrder V] [Fintype H]

omit [Fintype V] in
/-- No edge is clipped when every insertion coefficient vanishes. -/
theorem clip_raw_zero {q : ℕ} (c : V → Fin q) (z : Cube (Edge V))
    (ord : H → ℕ) (A : RawExpansion.Copies V H) (e : Edge V) :
    clip (raw c z ord A 0 e) = raw c z ord A 0 e := by
  by_cases h : c e.val.1 = c e.val.2 <;> cases hh : z e <;> norm_num [raw,h,hh,clip,sign]

private theorem average_pilots {q : ℕ} [NeZero q] (c : V → Fin q) (ord : H → ℕ)
    (A : RawExpansion.Copies V H) (S : Finset (Edge V)) :
    avg (fun z => ∏ e ∈ S, raw c z ord A 0 e) =
      (-1:ℝ)^S.card * (if respects (patternGraph S) c then 1 else 0) := by
  classical
  let mono (e : Edge V) : Prop := c e.val.1 = c e.val.2
  let U := S.filter (fun e => ¬mono e)
  let K (e : Edge V) : ℝ := if mono e then -1 else 1/2
  have he (e : Edge V) (z : Cube (Edge V)) :
      raw c z ord A 0 e = K e * (if ¬mono e then sign (z e) else 1) := by
    by_cases hh : mono e <;> simp [raw,K,mono,hh,show c e.val.1 = c e.val.2 ↔ mono e from Iff.rfl]
  have hx (z : Cube (Edge V)) :
      ∏ e ∈ S, raw c z ord A 0 e = (∏ e ∈ S,K e)*character U z := by
    simp only [he,Finset.prod_mul_distrib,character,Finset.prod_ite_mem_eq]
    rw [show U = S.filter (fun e => ¬mono e) from rfl,Finset.prod_filter]
  have hu : U = ∅ ↔ ∀ e ∈ S, mono e := by simp [U,Finset.filter_eq_empty_iff]
  have hr : respects (patternGraph S) c ↔ ∀ e ∈ S, mono e := by
    constructor
    · intro h e he
      exact h (show (patternGraph S).Adj e.val.1 e.val.2 from ⟨e,he,Or.inl rfl⟩)
    · rintro h u v ⟨e,he, h₁ | h₂⟩
      · simpa [mono, h₁] using h e he
      · simpa [mono, h₂,eq_comm] using h e he
  have hav : avg (character U) = if U = ∅ then 1 else 0 := by
    simpa [avg,uniform,Fintype.card_fun] using character_orthogonal U ∅
  simp_rw [hx]
  rw [avg_mul,hav,hr]
  by_cases h : ∀ e ∈ S, mono e
  · rw [if_pos (hu.mpr h),if_pos h]
    simp only [mul_one]
    simpa [K] using Finset.prod_congr (s₂:=S) rfl (fun e he => if_pos (h e he) : ∀ e ∈ S, K e = (-1:ℝ))
  · rw [if_neg h,if_neg (hu.not.mpr h),mul_zero,mul_zero]

/-- Exact unclipped moment for every edge pattern at zero parameters.
The exponent is the color rank of its actual graph. -/
theorem raw_zero {q : ℕ} [NeZero q] (ord : H → ℕ) (A : RawExpansion.Copies V H)
    (S : Finset (Edge V)) :
    avg (fun p : (V → Fin q) × Cube (Edge V) => ∏ e ∈ S, raw p.1 p.2 ord A 0 e) =
      (-1:ℝ)^S.card * ((q:ℝ)^forcedRank (patternGraph S))⁻¹ := by
  rw [avg_iterated (fun (c : V → Fin q) (z : Cube (Edge V)) => ∏ e ∈ S, raw c z ord A 0 e)]
  simp_rw [average_pilots]
  rw [avg_mul]
  have h := equality_mass (patternGraph S) q (Nat.pos_of_ne_zero (NeZero.ne q))
  have ei : @Pi.instFintype V (fun _ => Fin q) (Classical.decEq V) ‹Fintype V› (fun _ => Fin.fintype q) =
      @Pi.instFintype V (fun _ => Fin q) LinearOrder.toDecidableEq ‹Fintype V› (fun _ => Fin.fintype q) := Subsingleton.elim _ _
  rw [ei] at h
  exact congrArg ((-1:ℝ)^S.card * ·) h

/-- Exact clipped moment at zero parameters on the same edge indicators. -/
theorem clipped_zero {q n h : ℕ} [NeZero q] (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) (S : Finset (Edge (Fin n))) :
    clippedMoment ord pat (q:=q) S 0 =
       (-1:ℝ)^S.card * ((q:ℝ)^forcedRank (patternGraph S))⁻¹ := by
  unfold clippedMoment
  simp_rw [clip_raw_zero]
  exact raw_zero ord (families ord pat n) S


section Triangle
open LeadingPatterns Catalogue

/-- A graph connected on its used vertices has color rank exactly v-1, including
when its host contains isolated vertices. -/
theorem rank_of_core {n : ℕ} (S : Finset (Edge (Fin n))) (hc : (core S).Connected) :
    forcedRank (patternGraph S) = (edgeVertices S).card-1 := by
  let l (e : S) : edgeVertices S :=
    ⟨e.val.val.1,Finset.mem_biUnion.mpr ⟨e.val,e.property,Finset.mem_insert_self ..⟩⟩
  let r (e : S) : edgeVertices S :=
    ⟨e.val.val.2,Finset.mem_biUnion.mpr ⟨e.val,e.property,by simp⟩⟩
  let f : edgeVertices S ↪ Fin n := Function.Embedding.subtype _
  have hg : RawExpansion.equalGraph (fun _ : S => true) l r = core S := by
    ext x y
    change _ ↔ (patternGraph S).Adj x.val y.val
    rw [←DiagramConnectivity.equalGraph_true_eq_patternGraph]
    constructor
    · rintro ⟨hne,e,_,⟨hh,ht⟩|⟨hh,ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),e,rfl,Or.inl ⟨congrArg Subtype.val hh,congrArg Subtype.val ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),e,rfl,Or.inr ⟨congrArg Subtype.val hh,congrArg Subtype.val ht⟩⟩
    · rintro ⟨hne,e,_,⟨hh,ht⟩|⟨hh,ht⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),e,rfl,Or.inl ⟨Subtype.ext hh,Subtype.ext ht⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),e,rfl,Or.inr ⟨Subtype.ext hh,Subtype.ext ht⟩⟩
  have h := RowDecomposition.forced_rank_embedding f (fun _ : S => true) l r
  rw [hg] at h
  rw [←DiagramConnectivity.equalGraph_true_eq_patternGraph S]
  refine h.trans ?_
  unfold forcedRank
  have hn := Nat.card_eq_one_iff_unique.mpr ⟨hc.preconnected.subsingleton_connectedComponent,
    Nonempty.map (core S).connectedComponentMk hc.nonempty⟩
  simp only [hn,Fintype.card_coe]

/-- The actual raw and clipped moments of every three-edge, three-vertex triangle. -/
theorem triangle_zero {h n q : ℕ} [NeZero q] (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) (S : Finset (Edge (Fin n)))
    (hc : (core S).Connected) (hv : (edgeVertices S).card=3) (he : S.card=3) :
    rawMoment ord pat q S 0 = -((q:ℝ)^2)⁻¹ ∧
    clippedMoment ord pat (q:=q) S 0 = -((q:ℝ)^2)⁻¹ := by
  constructor
  · change avg _ = _
    rw [raw_zero,rank_of_core S hc,hv,he]; norm_num
  · rw [clipped_zero,rank_of_core S hc,hv,he]; norm_num

end Triangle


/-- Quantitative divergence of the triangle term throughout the color interval. -/
theorem triangle_sum_diverges {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n)) :
    Tendsto (fun n : ℕ => (n.choose 3 : ℝ) / ((k n / 2 : ℕ):ℝ)^4) atTop atTop := by
  have hncast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.atTop_div_const (by norm_num : (0:ℝ)<48)
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hncast))
  filter_upwards [Regime.palette hε,hk,eventually_ge_atTop 4] with n hp hi hn
  have hq : (0:ℝ)<(k n/2:ℕ) := by exact_mod_cast (hp _ hi).1
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  have hcount : (n:ℝ)^3 ≤ 48*(n.choose 3:ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.mul_one] at h
    have h' := congrArg ((↑) : ℕ → ℝ) h
    norm_num [Nat.cast_sub (by omega : 2≤n),Nat.cast_sub (by omega : 1≤n)] at h'
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-4 by linarith) (sq_nonneg (n:ℝ)),
      mul_nonneg (show 0 ≤ (n:ℝ)-4 by linarith) (show 0 ≤ (n:ℝ) by positivity)]
  have hqu : ((k n/2:ℕ):ℝ) ≤ (n:ℝ)^(2/3:ℝ) :=
    (by exact_mod_cast Nat.div_le_self (k n) 2 : ((k n/2:ℕ):ℝ) ≤ k n).trans
      (hi.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  have hfour := pow_le_pow_left₀ hq.le hqu 4
  have hmul := mul_le_mul_of_nonneg_left hfour (Real.rpow_nonneg hnpos.le (1/3:ℝ))
  rw [←Real.rpow_mul_natCast hnpos.le,←Real.rpow_add hnpos] at hmul
  norm_num at hmul
  rw [div_le_div_iff₀ (by norm_num) (pow_pos hq _)]
  exact hmul.trans (by simpa [mul_comm] using hcount)


open LeadingPatterns Catalogue PatternCount RowDecomposition

private theorem minimum_order (N : ℕ) (i : Fin (size N)) : 3 ≤ orders N i := by
  let S := templates N i
  obtain ⟨e,he⟩ := (eligible_rep (ordered N i)).1
  have ha : (patternGraph S).Adj e.val.1 e.val.2 := ⟨e,he,Or.inl rfl⟩
  have hd := ha.degree_pos_left
  have heven := (eligible_rep (ordered N i)).2.2 e.val.1
  change Even ((patternGraph S).degree e.val.1) at heven
  have hlt := (patternGraph S).degree_lt_card_verts e.val.1
  simp only [Fintype.card_fin] at hlt
  change (patternGraph S).degree e.val.1 < orders N i at hlt
  obtain ⟨t,ht⟩ := heven
  omega

private theorem combine_row {x b p L A B K M t u : ℝ}
    (hx : x = 3/4*p*b + L+A) (hz : -1=L+B) (hA : |A|≤K*(t+u)) (hB : |B|≤K*(t+u))
    (he : |(3/4)*b*(p-1)|≤M*t) (hn : 0≤M*u) :
    |x-(3/4*b-1)|≤(M+2*K)*(t+u) := by
  apply abs_le.mpr
  constructor <;> linarith only [hx,hz,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hB).1,(abs_le.mp hB).2,hn]

set_option maxHeartbeats 1500000 in
/-- A three-vertex catalogue row differs from (-1 + 3β/4) only by the
rarity of a collision in its diagonal and the previously counted remainder. -/
theorem triangle_row_bound {N n q : ℕ} (hn : N ≤ n) (i : Fin (size N))
    (hv : orders N i = 3) (he : (templates N i).card=3) (hq : 0 < q)
    (hratio : (n:ℝ)/(q:ℝ)^2≤1) (β : Fin (size N) → ℝ) (M : ℝ)
    (hM : 1≤M) (hb : ∀ j, |β j|≤M) :
    |(q:ℝ)^2 * rawMoment (orders N) (templates N) q (sample N n i) β -
        ((3/4:ℝ)*β i - 1)| ≤
      (3*M + 2*((3*N+1:ℕ):ℝ)*(countFactor (size N) N 3 * M^3)) *
        (1/(q:ℝ) + n/(q:ℝ)^2) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let S := sample N n i
  let A := families (orders N) (templates N) n
  have hs : Spans (orders N) (templates N) := fun j => spans (ordered N j)
  have htype : ∀ t, S ∈ A t ↔ t = i := sample_unique hn i
  have hi := (htype i).mpr rfl
  have hvc := copy_order (orders N) (templates N) hs hi
  have hsv : (edgeVertices S).card=3 := hvc.symm.trans hv
  have hse : S.card=3 := (sample_card hn i).trans he
  have hcore : (core S).Connected := by
    obtain ⟨iso⟩ := copy_iso _ (hs i) S hi
    exact iso.connected_iff.mp (eligible_rep (ordered N i)).2.1
  have hzero := (triangle_zero (q:=q) (orders N) (templates N) S hcore hsv hse).1
  have hz (j : Fin (size N)) : |(0 : Fin (size N)→ℝ) j| ≤ M := by simp; linarith
  have hA := row_identity A S (orders N) i hi hvc ((minimum_order N i).trans' (by decide)) q hq β
  have hB := row_identity A S (orders N) i hi hvc ((minimum_order N i).trans' (by decide)) q hq 0
  have hlower := lower_only A S (orders N) i htype (fun _ _ hk => copy_order _ _ hs hk)
    β 0 (fun t ht => by have := minimum_order N t; omega) q
  have hrem (x : Fin (size N) → ℝ) (hx : ∀ j, |x j| ≤ M) :=
    remainder_bound (orders N) (templates N) S hs (Finset.card_pos.mp (by omega)) N
      (fun j => (order_bounds N j).2) (fun j => (minimum_order N j).trans' (by decide))
      i hi (CatalogueCalibration.sample_rank hn i) q hq hratio x M hM hx
  have hA' := hrem β hb
  have hB' := hrem 0 hz
  change (q:ℝ)^((edgeVertices S).card-1) * rawMoment _ _ q S β = _ at hA
  change (q:ℝ)^((edgeVertices S).card-1) * rawMoment _ _ q S 0 = _ at hB
  rw [hlower] at hA
  rw [hzero] at hB
  simp only [hsv,hse,Pi.zero_apply,mul_zero,zero_add] at hA hB
  norm_num at hA hB
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hp := properMass_bounds S q hq
  rw [hse] at hp
  have herr : |(3/4:ℝ)*β i*(properMass S q-1)| ≤ 3*M*(1/(q:ℝ)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3/4:ℝ)),abs_of_nonpos (by linarith [hp.2] : properMass S q-1 ≤ 0)]
    have hpi : -(properMass S q-1) ≤ 3/(q:ℝ) := by norm_num at hp; linarith [hp.1]
    have h3 : 3/4 * |β i| ≤ M := by linarith [hb i,abs_nonneg (β i)]
    calc
      _ ≤ M * (3/(q:ℝ)) := mul_le_mul h3 hpi (by linarith only [hp.2]) (by linarith only [hM])
      _ = _ := by ring
  simp only [hse] at hA' hB'
  have hw : (0:ℝ) ≤ (n:ℝ)/(q:ℝ)^2 := by positivity
  have hMm := mul_nonneg (show 0 ≤ 3*M by linarith) hw
  simpa only [mul_assoc] using combine_row hA hB hA' hB' herr hMm


private theorem scaled_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * Real.exp (-(n:ℝ)^δ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/δ) 1 (by norm_num)).comp
    ((tendsto_rpow_atTop hδ).comp hn)
  apply h.congr'
  filter_upwards with n
  change ((n:ℝ)^δ)^(2/δ) * Real.exp (-1*((n:ℝ)^δ)) = _
  rw [←Real.rpow_mul (by positivity),show δ*(2/δ) = 2 by field_simp]
  simp

/-- The actual normalized clipped moment has triangle limit (3/4)β−1 along
every admissible sequence, uniformly in the sense that β may vary throughout
any one fixed box. -/
theorem triangle_row_limit {N : ℕ} (i : Fin (size N))
    (hv : orders N i=3) (he : (templates N i).card=3)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n))
    (β : ℕ → Fin (size N) → ℝ) (M : ℝ) (hM : 1≤M)
    (hb : ∀ᶠ n in atTop, ∀ j, |β n j| ≤ M) :
    Tendsto (fun n => normalized (orders N) (templates N) (k n/2) (sample N n) (β n) i -
      ((3/4:ℝ)*β n i-1)) atTop (𝓝 0) := by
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
  let K := 3*M+2*((3*N+1:ℕ):ℝ)*(countFactor (size N) N 3*M^3)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (-(n:ℝ)^δ) +
      K*(1/(q n:ℝ)+(n:ℝ)/(q n:ℝ)^2)) atTop (𝓝 0) := by
    simpa [q,one_div] using (scaled_tail hδ).add (hsmall.const_mul K)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ ht
  have hclip := actual_clipping_uniform (orders N) (templates N) (fun j => (order_bounds N j).1)
    ell (le_max_left ..) (fun j => (edge_bound N j).trans (le_max_right ..)) (by linarith : 0≤M)
  have hρ := Regime.external_ratio_tends_zero hε k hk
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 3
  filter_upwards [Regime.palette hε,hk,hclip,hρ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hb,hlog,eventually_ge_atTop N] with n hp hi hc hr hβ hl hN
  have hqp := (hp _ hi).1
  have hqR : (0:ℝ)<q n := by exact_mod_cast hqp
  have hnq : n ≤ (q n)^2 := by
    have := (div_le_iff₀ (pow_pos hqR 2)).mp hr.le
    exact_mod_cast (by simpa using this : (n:ℝ)≤(q n:ℝ)^2)
  change 3 ≤ Real.log n at hl
  have hlen : ((sample N n i).card:ℝ)≤(Real.log n)^2 := by
    rw [sample_card hN i,he]; norm_num; nlinarith [sq_nonneg (Real.log n-3)]
  have hc' := hc (q n) hnq (β n) hβ (sample N n i) hlen
  have hcoef : (q n:ℝ)^2 ≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ hqR.le (by exact_mod_cast (hp _ hi).2.2.2.1) _
  have hrow := triangle_row_bound hN i hv he hqp hr.le (β n) M hM hβ
  simp only [normalized,hv, Nat.reduceSub]
  let C := clippedMoment (orders N) (templates N) (q:=q n) (sample N n i) (β n)
  let R := rawMoment (orders N) (templates N) (q n) (sample N n i) (β n)
  change |(q n:ℝ)^2*C - _| ≤ _
  apply (abs_sub_le _ ((q n:ℝ)^2*R) _).trans
  apply add_le_add _ hrow
  rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
  exact mul_le_mul hcoef hc' (abs_nonneg _) (sq_nonneg _)

/-- Consequently every bounded selection of calibrated parameters has
triangle coordinate tending to 4/3. -/
theorem calibrated_triangle_limit {N : ℕ} (i : Fin (size N))
    (hv : orders N i=3) (he : (templates N i).card=3)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n))
    (β : ℕ → Fin (size N) → ℝ) (M : ℝ) (hM : 1≤M) (hb : ∀ᶠ n in atTop, ∀ j, |β n j|≤M)
    (hcal : ∀ᶠ n in atTop, normalized (orders N) (templates N) (k n/2) (sample N n) (β n)=0) :
    Tendsto (fun n => β n i) atTop (𝓝 (4/3:ℝ)) := by
  have h := triangle_row_limit i hv he hε k hk β M hM hb
  have hh := h.const_mul (-4/3:ℝ) |>.add (tendsto_const_nhds (x:=(4/3:ℝ)))
  have hlim : Tendsto (fun n => (-4/3:ℝ)*(normalized (orders N) (templates N) (k n/2)
      (sample N n) (β n) i-(3/4*β n i-1))+4/3) atTop (𝓝 (4/3:ℝ)) := by simpa using hh
  apply hlim.congr'
  filter_upwards [hcal] with n hn
  simp only [hn,Pi.zero_apply]
  ring


/-- The complete three-vertex edge pattern is present in each catalogue with cutoff ≥ 3. -/
def triangle : Finset (Edge (Fin 3)) := Finset.univ

theorem triangle_card : triangle.card=3 := by decide

theorem triangle_eligible : Eligible triangle := by
  have G : patternGraph triangle = ⊤ := by
    ext x y
    constructor
    · exact fun h => h.ne
    · intro h
      rcases lt_or_gt_of_ne h with hp|hp
      · exact ⟨⟨(x,y),hp⟩,Finset.mem_univ _,Or.inl rfl⟩
      · exact ⟨⟨(y,x),hp⟩,Finset.mem_univ _,Or.inr rfl⟩
  refine ⟨Finset.card_pos.mp (by rw [triangle_card]; decide),G ▸ SimpleGraph.connected_top,?_⟩
  intro x
  have hdeg : (patternGraph triangle).degree x = Fintype.card (Fin 3)-1 :=
    (SimpleGraph.degree_eq_card_sub_one _ _).mpr (by
      intro y hy; rw [G]; exact hy)
  rw [hdeg]; decide

theorem triangle_row_exists {N : ℕ} (hN : 3 ≤ N) :
    ∃ i : Fin (size N), orders N i=3 ∧ (templates N i).card=3 := by
  let S : Pattern 3 := ⟨triangle,triangle_eligible⟩
  obtain ⟨c,hc⟩ := in_catalogue hN S
  let j : ListOfTypes N := ⟨⟨3,by omega⟩,c⟩
  let i := (ordered N).symm j
  have hi : ordered N i = j := (ordered N).apply_symm_apply j
  obtain ⟨f,hf⟩ := (mem_copies _ _).mp hc
  refine ⟨i,by simp [orders,hi,j,order],?_⟩
  change (representative (ordered N i)).card=3
  rw [hi]
  change (representative j).image (relabel f) = triangle at hf
  rw [←triangle_card,←hf,Finset.card_image_of_injective _ (Equivariance.relabel_injective f)]



/-- A sequence of the paper's simultaneous exact calibration vectors exists and
its triangle coordinate converges. The hypotheses mention only the color regime. -/
theorem exact_calibration_with_triangle {N : ℕ} (hN : 3≤N)
    {ε : ℝ} (hε : 0<ε) (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n)) :
    ∃ (i : Fin (size N)) (β : ℕ → Calibration.Params (size N)),
      orders N i=3 ∧ (templates N i).card=3 ∧
      (∀ᶠ n in atTop, normalized (orders N) (templates N) (k n/2) (sample N n) (β n)=0) ∧
      Tendsto (fun n => β n i) atTop (𝓝 (4/3:ℝ)) := by
  obtain ⟨i,hi,he⟩ := triangle_row_exists hN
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
  refine ⟨i,β,hi,he,hz,calibrated_triangle_limit i hi he hε k hk β
    (1+∑ j,R j) (by linarith [Finset.sum_nonneg (s:=Finset.univ) fun j _ => (hR j).le]) ?_ hz⟩
  filter_upwards [hp] with n hn
  intro j
  have h1 := hn.1.1 j
  have h2 := hn.1.2 j
  change -(R j) ≤ β n j at h1
  have hu := Finset.single_le_sum (s:=Finset.univ) (f:=R) (fun t _ => (hR t).le) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem triangle_vertices : edgeVertices triangle = Finset.univ := by decide

private theorem even_image {a n : ℕ} (f : Fin a ↪ Fin n) (S : Finset (Edge (Fin a)))
    (he : ∀ j, Even (Switching.degree (endpoints S) j)) (v : Fin n) :
    Even (Switching.degree (endpoints (S.image (relabel f))) v) := by
  rw [LowDegrees.degree_count, Finset.filter_image,
    Finset.card_image_of_injective _ (Equivariance.relabel_injective f)]
  by_cases hv : ∃ j, f j=v
  · obtain ⟨j,rfl⟩ := hv
    have hf : (S.filter fun e => f j = (relabel f e).val.1 ∨ f j = (relabel f e).val.2) =
        S.filter fun e => j=e.val.1 ∨ j=e.val.2 := by
      apply Finset.filter_congr
      intro e _
      rcases Equivariance.relabel_endpoints f e with h|h <;> rw [h] <;> simp [or_comm]
    rw [hf,←LowDegrees.degree_count]; exact he _
  · have hf : (S.filter fun e => v = (relabel f e).val.1 ∨ v = (relabel f e).val.2) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e _
      rcases Equivariance.relabel_endpoints f e with h|h <;> rw [h] <;>
        rintro (hh|hh) <;> exact hv ⟨_,hh.symm⟩
    rw [hf]; exact Even.zero

/-- The true switched planted law gives the same value on every embedded triangle. -/
theorem planted_triangle {h n q : ℕ} [NeZero q] (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) (f : Fin 3 ↪ Fin n) :
    moment (planted q ord (families ord pat n) 0) (triangle.image (relabel f)) =
      -((q:ℝ)^2)⁻¹ := by
  let S := triangle.image (relabel f)
  have hs : ∀ j, j ∈ edgeVertices triangle := by simp [triangle_vertices]
  obtain ⟨iso⟩ := copy_iso triangle hs S ((mem_copies _ _).mpr ⟨f,rfl⟩)
  have hv : (edgeVertices S).card=3 := by
    rw [show edgeVertices S = _ from vertices_image f triangle,
      Finset.card_image_of_injective _ f.injective,triangle_vertices]; simp
  have he : S.card=3 := (Finset.card_image_of_injective _ (Equivariance.relabel_injective f)).trans triangle_card
  have hall (v : Fin n) : Even (Switching.degree (endpoints S) v) :=
    even_image f triangle (fun j => by rw [Bridges.degree_eq_graph_degree]; exact triangle_eligible.2.2 j) v
  rw [planted_moment,if_pos hall]
  exact (triangle_zero (q:=q) ord pat S (iso.connected_iff.mp triangle_eligible.2.1) hv he).2

abbrev Triple (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 3)

def tripleEmbedding {n : ℕ} (U : Triple n) : Fin 3 ↪ Fin n :=
  ((U.val.equivFinOfCardEq (Finset.mem_powersetCard.mp U.property).2).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

def tripleEdges {n : ℕ} (U : Triple n) := triangle.image (relabel (tripleEmbedding U))

theorem endpoints_triple {n : ℕ} (U : Triple n) : edgeVertices (tripleEdges U) = U.val := by
  rw [tripleEdges,vertices_image,triangle_vertices]
  ext x
  constructor
  · rintro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ((U.val.equivFinOfCardEq (Finset.mem_powersetCard.mp U.property).2).symm j).property
  · intro hx
    let e := U.val.equivFinOfCardEq (Finset.mem_powersetCard.mp U.property).2
    exact Finset.mem_image.mpr ⟨e ⟨x,hx⟩,Finset.mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

theorem tripleEdges_injective (n : ℕ) : Function.Injective (@tripleEdges n) := by
  intro U V h
  apply Subtype.ext
  simpa only [endpoints_triple] using congrArg edgeVertices h

/-- Exact contribution of the distinct labeled triangles to the squared Walsh norm. -/
theorem triangle_contribution {h n q : ℕ} [NeZero q] (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) :
    (∑ S ∈ (Finset.univ : Finset (Triple n)).image tripleEdges,
      (moment (planted q ord (families ord pat n) 0) S)^2) =
      (n.choose 3 : ℝ) / (q:ℝ)^4 := by
  rw [Finset.sum_image (tripleEdges_injective n).injOn]
  simp only [tripleEdges,planted_triangle,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    Finset.card_powersetCard,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Extend the total triangle contribution by zero on the empty palette,
so an asymptotic theorem can quantify over arbitrary sequences of color counts. -/
def squaredTriangleSum {h : ℕ} (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) (n q : ℕ) : ℝ :=
  if hp : 0<q then
    letI : NeZero q := ⟨hp.ne'⟩
    ∑ S ∈ (Finset.univ : Finset (Triple n)).image tripleEdges,
      (moment (planted q ord (families ord pat n) 0) S)^2
  else 0

theorem actual_triangle_divergence {h : ℕ} (ord : Fin h → ℕ)
    (pat : (j : Fin h) → Finset (Edge (Fin (ord j)))) {ε : ℝ} (hε : 0<ε)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, Regime.inRange ε n (k n)) :
    Tendsto (fun n => squaredTriangleSum ord pat n (k n/2)) atTop atTop := by
  apply (triangle_sum_diverges hε k hk).congr'
  filter_upwards [Regime.palette hε,hk] with n hp hh
  have hq := (hp (k n) hh).1
  let _ : NeZero (k n/2) := ⟨hq.ne'⟩
  simpa only [squaredTriangleSum,dif_pos hq] using (triangle_contribution (q:=k n/2) (n:=n) ord pat).symm

end PlantedColoring.TriangleCalibration

