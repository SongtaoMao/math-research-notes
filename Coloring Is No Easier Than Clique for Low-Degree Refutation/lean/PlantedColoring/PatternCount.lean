import PlantedColoring.LeadingPatterns

import PlantedColoring.RootedCopies

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-! Encode diagrams of the actual rooted-copy catalogue. After the set of external
vertices is recorded, the rest of the code uses only ranks of original vertices,
external vertices and roots, independently of the ambient graph size. -/
noncomputable section
open scoped Classical BigOperators
open Finset
namespace PlantedColoring.PatternCount
open GraphLaw (Edge)
open RawExpansion LeadingPatterns
open MomentMap (copies families relabel)

variable {n h : ℕ} (ord : Fin h → ℕ)
variable (pattern : (t : Fin h) → Finset (Edge (Fin (ord t))))

/-- Every vertex of a representative occurs on some edge. -/
def Spans : Prop := ∀ t (i : Fin (ord t)), i ∈ edgeVertices (pattern t)

private theorem relabel_pair {m : ℕ} (f : Fin m ↪ Fin n) (x : Edge (Fin m)) :
    ({(relabel f x).val.1, (relabel f x).val.2} : Finset (Fin n)) =
      {f x.val.1, f x.val.2} := by
  unfold relabel
  split <;> simp [pair_comm]

private theorem covered_image {m : ℕ} (F : Finset (Edge (Fin m))) (f : Fin m ↪ Fin n)
    (i : Fin m) (hi : i ∈ edgeVertices F) : f i ∈ edgeVertices (F.image (relabel f)) := by
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  apply mem_biUnion.mpr
  refine ⟨relabel f e,mem_image_of_mem _ he,?_⟩
  rw [relabel_pair]
  simp only [mem_insert,mem_singleton] at hi ⊢
  exact hi.imp (congrArg f) (congrArg f)

/-- Slots for one root. A copy is described by its template and the images of
the finitely many template vertices. -/
abbrev Slot (X : Type*) := Bool ⊕ (Σ t : Fin h, Fin (ord t) → X)

private def mapSlot {X Y : Type*} (f : X → Y) : Slot ord X → Slot ord Y
  | .inl b => .inl b
  | .inr ⟨t,g⟩ => .inr ⟨t,f ∘ g⟩

private def witness {t : Fin h} {K : Finset (Edge (Fin n))}
    (hK : K ∈ copies n (pattern t)) : Fin (ord t) ↪ Fin n :=
  Classical.choose ((MomentMap.mem_copies _ _).mp hK)

private theorem witness_spec {t : Fin h} {K : Finset (Edge (Fin n))}
    (hK : K ∈ copies n (pattern t)) :
    (pattern t).image (relabel (witness ord pattern hK)) = K :=
  Classical.choose_spec ((MomentMap.mem_copies _ _).mp hK)

private def fullSlot {e : Edge (Fin n)} : Choice (families ord pattern n) e → Slot ord (Fin n)
  | .inl b => .inl b
  | .inr ⟨t,K⟩ => .inr ⟨t, (witness ord pattern (mem_filter.mp K.property).1 : _ → _)⟩

private theorem fullSlot_injective (e : Edge (Fin n)) : Function.Injective (fullSlot ord pattern (e := e)) := by
  intro x y hxy
  rcases x with b | ⟨t,K⟩ <;> rcases y with c | ⟨u,L⟩
  · exact congrArg Sum.inl (Sum.inl.inj hxy)
  · contradiction
  · contradiction
  · have hh := Sum.inr.inj hxy
    have htu : t = u := congrArg Sigma.fst hh
    subst u
    have he : (witness ord pattern (mem_filter.mp K.property).1 : _ → _) =
        (witness ord pattern (mem_filter.mp L.property).1 : _ → _) := eq_of_heq (Sigma.mk.inj hh).2
    have hw := DFunLike.coe_injective he
    have hK := witness_spec ord pattern (mem_filter.mp K.property).1
    have hL := witness_spec ord pattern (mem_filter.mp L.property).1
    have hKL : K = L := Subtype.ext (hK.symm.trans ((congrArg
      (fun f : Fin (ord t) ↪ Fin n => (pattern t).image (relabel f)) hw).trans hL))
    cases hKL
    rfl

/-- An unused rank is reserved for vertices outside the two named sets. Such
a rank never occurs in a genuinely used slot. -/
abbrev VertexName (v w : ℕ) := Option (Fin v ⊕ Fin w)

private def name {w : ℕ} (B Q : Finset (Fin n)) (hQ : Q.card = w) (z : Fin n) : VertexName B.card w :=
  if hb : z ∈ B then some (.inl ((B.orderIsoOfFin rfl).symm ⟨z,hb⟩))
  else if hq : z ∈ Q then some (.inr ((Q.orderIsoOfFin hQ).symm ⟨z,hq⟩)) else none

private def readName {w : ℕ} (B Q : Finset (Fin n)) (hQ : Q.card = w) :
    VertexName B.card w → Option (Fin n)
  | some (.inl i) => some ((B.orderIsoOfFin rfl) i).val
  | some (.inr i) => some ((Q.orderIsoOfFin hQ) i).val
  | none => none

private theorem read_name {w : ℕ} (B Q : Finset (Fin n)) (hQ : Q.card = w) (z : Fin n)
    (hz : z ∈ B ∪ Q) : readName B Q hQ (name B Q hQ z) = some z := by
  by_cases hb : z ∈ B
  · simp [name,hb,readName]
  · have hq := (mem_union.mp hz).resolve_left hb
    simp [name,hb,hq,readName]

variable {F : Finset (Edge (Fin n))}

def external (d : Diagram (families ord pattern n) F) : Finset (Fin n) :=
  insertionVertices d \ edgeVertices F

private theorem used_mem (hs : Spans ord pattern) (d : Diagram (families ord pattern n) F)
    (e : F) (t : Fin h) (K : {S // S ∈ ((families ord pattern n) t).filter (e.val ∈ ·)})
    (he : d e = .inr ⟨t,K⟩) (i : Fin (ord t)) :
    witness ord pattern (mem_filter.mp K.property).1 i ∈ edgeVertices F ∪ external ord pattern d := by
  have hi := covered_image (pattern t) (witness ord pattern (mem_filter.mp K.property).1) i (hs t i)
  rw [witness_spec ord pattern (mem_filter.mp K.property).1] at hi
  have hv : witness ord pattern (mem_filter.mp K.property).1 i ∈ insertionVertices d := by
    apply mem_biUnion.mpr
    exact ⟨e, mem_univ _, by simpa [he] using hi⟩
  by_cases hb : witness ord pattern (mem_filter.mp K.property).1 i ∈ edgeVertices F
  · exact mem_union_left _ hb
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hb⟩)

abbrev Stratum (F : Finset (Edge (Fin n))) (w : ℕ) :=
  {d : Diagram (families ord pattern n) F // externalCount d = w}

abbrev Names (n w : ℕ) := {Q : Finset (Fin n) // Q ∈ univ.powersetCard w}

/-- This finite type has no ambient vertex parameter. -/
abbrev Code (d v w : ℕ) := Fin d → Slot ord (VertexName v w)

private def rootOrder (F : Finset (Edge (Fin n))) : F ≃ Fin F.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

private def codedAt {w : ℕ} (d : Stratum ord pattern F w) (e : F) :
    Slot ord (VertexName (edgeVertices F).card w) :=
  mapSlot ord (name (edgeVertices F) (external ord pattern d.val) d.property)
    (fullSlot ord pattern (d.val e))

def encode {w : ℕ} (d : Stratum ord pattern F w) :
    Names n w × Code ord F.card (edgeVertices F).card w :=
  let Q := external ord pattern d.val
  (⟨Q, mem_powersetCard.mpr ⟨subset_univ _,d.property⟩⟩, fun i =>
    codedAt ord pattern d ((rootOrder F).symm i))

private def readSlot {w : ℕ} (s : Names n w × Code ord F.card (edgeVertices F).card w)
    (e : F) : Slot ord (Option (Fin n)) :=
  mapSlot ord (readName (edgeVertices F) s.1.val (mem_powersetCard.mp s.1.property).2)
    (s.2 (rootOrder F e))

private theorem read_encode (hs : Spans ord pattern) {w : ℕ}
    (d : Stratum ord pattern F w) (e : F) :
    readSlot ord (encode ord pattern d) e = mapSlot ord some (fullSlot ord pattern (d.val e)) := by
  change mapSlot ord (readName (edgeVertices F) (external ord pattern d.val) d.property)
    (codedAt ord pattern d ((rootOrder F).symm ((rootOrder F) e))) = _
  rw [(rootOrder F).symm_apply_apply e]
  unfold codedAt
  cases he : d.val e with
  | inl b => rfl
  | inr x =>
    obtain ⟨t,K⟩ := x
    simp only [fullSlot,mapSlot,Sum.inr.injEq]
    congr 1
    funext i
    exact read_name _ _ d.property _ (used_mem ord pattern hs d.val e t K he i)

private theorem map_some_injective {X : Type*} : Function.Injective (mapSlot ord (@some X)) := by
  intro a b hab
  rcases a with a | ⟨t,a⟩ <;> rcases b with b | ⟨u,b⟩
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · contradiction
  · contradiction
  · have hh := Sum.inr.inj hab
    have htu : t = u := congrArg Sigma.fst hh
    subst u
    have he : some ∘ a = some ∘ b := eq_of_heq (Sigma.mk.inj hh).2
    have hfun : a = b := funext fun i => Option.some.inj (congrFun he i)
    cases hfun
    rfl

/-- The external name set and the ambient-free code uniquely determine the
original dependent choice at every root. -/
theorem encode_injective (hs : Spans ord pattern) (F : Finset (Edge (Fin n))) (w : ℕ) :
    Function.Injective (encode ord pattern (F := F) (w := w)) := by
  intro a b hab
  apply Subtype.ext
  funext e
  apply fullSlot_injective ord pattern e.val
  apply map_some_injective ord
  rw [←read_encode ord pattern hs a e, ←read_encode ord pattern hs b e, hab]

/-- Exact size of the ambient-free code, determined only by the orders of the
templates, the number of roots, and the numbers of original and external vertices. -/
theorem code_card (d v w : ℕ) :
    Fintype.card (Code ord d v w) = (2 + ∑ t, (v+w+1)^(ord t))^d := by
  simp [Code,Slot,VertexName,Fintype.card_sum,Fintype.card_sigma,Nat.add_assoc]

/-- A quantitative bound for one external-vertex stratum. -/
theorem diagram_count (hs : Spans ord pattern) (F : Finset (Edge (Fin n))) (w L : ℕ)
    (ho : ∀ t, ord t ≤ L) :
    Fintype.card (Stratum ord pattern F w) ≤
      n.choose w * (2 + h*((edgeVertices F).card+w+1)^L)^F.card := by
  have h := Fintype.card_le_of_injective _ (encode_injective ord pattern hs F w)
  rw [Fintype.card_prod, code_card] at h
  have hnames : Fintype.card (Names n w) = n.choose w := by
    simp [Names,Fintype.card_subtype,card_powersetCard]
  rw [hnames] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _t : Fin _, ((edgeVertices F).card+w+1)^L :=
      Finset.sum_le_sum fun t _ => Nat.pow_le_pow_right (by omega) (ho t)
    _ = _ := by simp

private theorem image_vertices_subset {m : ℕ} (s : Finset (Edge (Fin m))) (f : Fin m ↪ Fin n) :
    edgeVertices (s.image (relabel f)) ⊆ univ.image f := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  rw [relabel_pair] at hx
  rcases mem_insert.mp hx with hh | hh
  · exact mem_image.mpr ⟨_,mem_univ _,hh.symm⟩
  · exact mem_image.mpr ⟨_,mem_univ _,(mem_singleton.mp hh).symm⟩

/-- A single template of order at most `L` has no more than `L` endpoints. -/
theorem copy_vertices_bound {t : Fin h} {K : Finset (Edge (Fin n))}
    (hK : K ∈ copies n (pattern t)) : (edgeVertices K).card ≤ ord t := by
  obtain ⟨f,rfl⟩ := (MomentMap.mem_copies _ _).mp hK
  apply (Finset.card_le_card (image_vertices_subset _ f)).trans
  simpa using (Finset.card_image_le (s := univ) (f := (f : _ → _)))

/-- When each template vertex is occupied, its order is exactly the number
of distinct vertices of every labeled copy. -/
theorem copy_order (hs : Spans ord pattern) {t : Fin h} {K : Finset (Edge (Fin n))}
    (hK : K ∈ copies n (pattern t)) : ord t = (edgeVertices K).card := by
  apply Nat.le_antisymm _ (copy_vertices_bound ord pattern hK)
  obtain ⟨f,rfl⟩ := (MomentMap.mem_copies _ _).mp hK
  let emb : Fin (ord t) ↪ ↑(edgeVertices ((pattern t).image (relabel f))) :=
    ⟨fun i => ⟨f i,covered_image _ f i (hs t i)⟩,
     fun i j he => f.injective (congrArg Subtype.val he)⟩
  simpa using Fintype.card_le_of_injective _ emb.injective

/-- With at most one insertion per root, at most `L*d` distinct external
vertices can occur. -/
theorem external_le (d : Diagram (families ord pattern n) F) (L : ℕ) (ho : ∀ t, ord t ≤ L) :
    externalCount d ≤ F.card*L := by
  apply (card_le_card (sdiff_subset :
    insertionVertices d \ edgeVertices F ⊆ insertionVertices d)).trans
  unfold insertionVertices
  rw [← show (univ : Finset F).card = F.card by simp]
  apply card_biUnion_le_card_mul
  intro e _
  split
  · simp
  · rename_i x _
    exact (copy_vertices_bound ord pattern (mem_filter.mp x.2.property).1).trans (ho x.1)

theorem original_vertices_le (F : Finset (Edge (Fin n))) : (edgeVertices F).card ≤ 2*F.card := by
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul F _ _ (fun e _ => by simp [e.property.ne])

/-- The connected-moment proof uses the same bound for any family of
templates of bounded order. The constant here is explicit. -/
theorem pattern_bound (hs : Spans ord pattern) (F : Finset (Edge (Fin n))) (hne : F.Nonempty)
    (w L : ℕ) (ho : ∀ t, ord t ≤ L) :
    let C := h+L+5
    Fintype.card (Stratum ord pattern F w) ≤ n^w * (C*F.card)^(C*F.card) := by
  let C := h+L+5
  let B := C*F.card
  have hd := card_pos.mpr hne
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hB : C ≤ B := by
    simpa [B] using Nat.mul_le_mul_left C (Nat.succ_le_of_lt hd)
  by_cases hw : w ≤ F.card * L
  · have hv := original_vertices_le F
    have hslots : (edgeVertices F).card+w+1 ≤ B := by
      dsimp [B,C]
      nlinarith
    have hBpos : 0 < B := by omega
    have hm : 2+h ≤ B := by dsimp [C] at hB; omega
    have hone := Nat.one_le_pow L B hBpos
    have hp := Nat.pow_le_pow_left hslots L
    have hrow : 2+h*((edgeVertices F).card+w+1)^L ≤ B^(L+1) := by
      calc
        _ ≤ 2+h*B^L := Nat.add_le_add_left (Nat.mul_le_mul_left h hp) _
        _ ≤ (2+h)*B^L := by nlinarith
        _ ≤ B*B^L := Nat.mul_le_mul_right _ hm
        _ = _ := (pow_succ' ..).symm
    apply (diagram_count ord pattern hs F w L ho).trans
    refine Nat.mul_le_mul (Nat.choose_le_pow n w) ?_
    calc
      _ ≤ (B^(L+1))^F.card := Nat.pow_le_pow_left hrow _
      _ = B^((L+1)*F.card) := (pow_mul ..).symm
      _ ≤ B^(C*F.card) := Nat.pow_le_pow_right hBpos
        (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  · have hempty : IsEmpty (Stratum ord pattern F w) := ⟨fun d =>
      hw (d.property ▸ external_le ord pattern d.val L ho)⟩
    simp [Fintype.card_eq_zero]

section Sums
variable {A T R : Type*} [Fintype A] [Fintype T] [AddCommMonoid R]

/-- Extend a diagram weight by zero on unrealized codes. -/
def codeWeight (f : A → T) (g : A → R) (c : T) : R :=
  if h : ∃ a, f a = c then g h.choose else 0

private theorem sum_codes (f : A → T) (hf : Function.Injective f) (g : A → R) :
    (∑ a, g a) = ∑ c, codeWeight f g c := by
  classical
  have hread (a : A) : codeWeight f g (f a) = g a := by
    have he : ∃ b, f b = f a := ⟨a,rfl⟩
    simp only [codeWeight,dif_pos he,hf he.choose_spec]
  calc
    _ = ∑ a, codeWeight f g (f a) := sum_congr rfl fun a _ => (hread a).symm
    _ = ∑ c ∈ (univ.image f), codeWeight f g c := (sum_image hf.injOn).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro c _ hc
      have hx : ¬ ∃ a, f a = c := by simpa using hc
      simp [codeWeight,hx]

/-- An exact sum over names and a fixed finite code space, valid also for
signed diagram values. Weights of unrealized codes vanish. -/
theorem stratum_sum {w : ℕ} (hs : Spans ord pattern)
    (g : Stratum ord pattern F w → R) :
    (∑ d, g d) = ∑ Q : Names n w, ∑ c : Code ord F.card (edgeVertices F).card w,
      codeWeight (encode ord pattern (F := F) (w := w)) g (Q,c) := by
  rw [sum_codes _ (encode_injective ord pattern hs F w) g, Fintype.sum_prod_type]

/-- Leading diagrams need no external name set. -/
theorem zero_code_injective (hs : Spans ord pattern) :
    Function.Injective (fun d : Stratum ord pattern F 0 => (encode ord pattern d).2) := by
  intro a b h
  apply encode_injective ord pattern hs F 0
  apply Prod.ext _ h
  apply Subtype.ext
  have ha : (encode ord pattern a).1.val = ∅ :=
    card_eq_zero.mp (mem_powersetCard.mp (encode ord pattern a).1.property).2
  have hb : (encode ord pattern b).1.val = ∅ :=
    card_eq_zero.mp (mem_powersetCard.mp (encode ord pattern b).1.property).2
  exact ha.trans hb.symm

theorem leading_sum (hs : Spans ord pattern) (g : Stratum ord pattern F 0 → R) :
    (∑ d, g d) = ∑ c : Code ord F.card (edgeVertices F).card 0,
      codeWeight (fun d : Stratum ord pattern F 0 => (encode ord pattern d).2) g c :=
  sum_codes _ (zero_code_injective ord pattern hs) g

/-- Regroup the full labeled expansion by its number of external vertices. -/
theorem sum_by_external (F : Finset (Edge (Fin n))) (L : ℕ) (ho : ∀ t, ord t ≤ L)
    (g : Diagram (families ord pattern n) F → R) :
    (∑ d, g d) = ∑ w ∈ range (F.card*L+1), ∑ d : Stratum ord pattern F w, g d.val := by
  have hm (d : Diagram (families ord pattern n) F)
      (_ : d ∈ (univ : Finset (Diagram (families ord pattern n) F))) :
      externalCount d ∈ range (F.card*L+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (external_le ord pattern d L ho))
  rw [← sum_fiberwise_of_maps_to hm g]
  apply sum_congr rfl
  intro w _
  exact Finset.sum_subtype _ (by simp) g

end Sums

/-- Summing the bound of a single labeled diagram pays the external-name
factor once; the factor `n/q²` is recovered for each external vertex. -/
theorem weighted_stratum (hs : Spans ord pattern) (F : Finset (Edge (Fin n))) (hne : F.Nonempty)
    (w L b : ℕ) (ho : ∀ t, ord t ≤ L) (q M : ℝ) (hq : 0 < q) (hM : 0 ≤ M)
    (g : Stratum ord pattern F w → ℝ) (hg : ∀ d, |g d| ≤ M/q^(b+2*w)) :
    let C := h+L+5
    |∑ d, g d| ≤ ((C*F.card:ℕ):ℝ)^(C*F.card) * (n/q^2)^w * M/q^b := by
  let C := h+L+5
  have hc := pattern_bound ord pattern hs F hne w L ho
  have hcr : (Fintype.card (Stratum ord pattern F w) : ℝ) ≤
      (n:ℝ)^w * ((C*F.card:ℕ):ℝ)^(C*F.card) := by exact_mod_cast hc
  calc
    _ ≤ ∑ d, |g d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Stratum ord pattern F w, M/q^(b+2*w) := sum_le_sum fun d _ => hg d
    _ = (Fintype.card (Stratum ord pattern F w):ℝ) * (M/q^(b+2*w)) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcr (by positivity)).trans_eq (by
      simp only [pow_add,pow_mul,div_pow]; ring)

section Transport
variable {m : ℕ}

/-- Increasing embeddings act on the canonical ordered representatives of
unordered edges without changing orientation. -/
def edgeMap (f : Fin m ↪o Fin n) : Edge (Fin m) ↪ Edge (Fin n) where
  toFun e := ⟨(f e.val.1,f e.val.2), f.strictMono e.property⟩
  inj' := by
    intro e e' he
    apply Subtype.ext
    exact Prod.ext (f.injective (congrArg (fun x => x.val.1) he))
      (f.injective (congrArg (fun x => x.val.2) he))

private theorem relabel_comp {k : ℕ} (g : Fin k ↪ Fin m) (f : Fin m ↪o Fin n)
    (e : Edge (Fin k)) : relabel (g.trans f.toEmbedding) e = edgeMap f (relabel g e) := by
  by_cases hlt : g e.val.1 < g e.val.2
  · simp [relabel,edgeMap,hlt,f.strictMono hlt]; rfl
  · have hn : ¬f (g e.val.1) < f (g e.val.2) := fun h => hlt (f.lt_iff_lt.mp h)
    simp [relabel,edgeMap,hlt,hn]; rfl

theorem vertices_map (K : Finset (Edge (Fin m))) (f : Fin m ↪o Fin n) :
    edgeVertices (K.map (edgeMap f)) = (edgeVertices K).map f.toEmbedding := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    change x ∈ ({f a.val.1,f a.val.2} : Finset (Fin n)) at hx
    rcases mem_insert.mp hx with h | h
    · exact mem_map.mpr ⟨_,mem_biUnion.mpr ⟨a,ha,mem_insert_self ..⟩,h.symm⟩
    · exact mem_map.mpr ⟨_,mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_singleton_self _)⟩,
        (mem_singleton.mp h).symm⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
    apply mem_biUnion.mpr
    refine ⟨edgeMap f a,mem_map_of_mem _ ha,?_⟩
    change f y ∈ ({f a.val.1,f a.val.2} : Finset (Fin n))
    simp only [mem_insert,mem_singleton] at hy ⊢
    exact hy.imp (congrArg f) (congrArg f)

private theorem image_comp {k : ℕ} (P : Finset (Edge (Fin k))) (g : Fin k ↪ Fin m)
    (f : Fin m ↪o Fin n) :
    (P.image (relabel g)).map (edgeMap f) = P.image (relabel (g.trans f.toEmbedding)) := by
  simp only [map_eq_image,image_image,Function.comp_def]
  exact Finset.image_congr fun e _ => (relabel_comp g f e).symm

theorem copy_maps {t : Fin h} (f : Fin m ↪o Fin n) {K : Finset (Edge (Fin m))}
    (hK : K ∈ copies m (pattern t)) : K.map (edgeMap f) ∈ copies n (pattern t) := by
  obtain ⟨g,rfl⟩ := (MomentMap.mem_copies _ _).mp hK
  exact (MomentMap.mem_copies _ _).mpr ⟨g.trans f.toEmbedding,(image_comp _ _ _).symm⟩

/-- A genuine copy entirely within an embedded vertex set pulls back to a
genuine copy of the same catalogue template. -/
theorem copy_descends (hs : Spans ord pattern) {t : Fin h} (f : Fin m ↪o Fin n)
    {B : Finset (Fin m)} {K : Finset (Edge (Fin n))} (hK : K ∈ copies n (pattern t))
    (hverts : edgeVertices K ⊆ B.map f.toEmbedding) :
    ∃ K₀ ∈ copies m (pattern t), K₀.map (edgeMap f) = K ∧ edgeVertices K₀ ⊆ B := by
  obtain ⟨g,rfl⟩ := (MomentMap.mem_copies _ _).mp hK
  have hc (i : Fin (ord t)) : ∃ j : Fin m, f j = g i := by
    obtain ⟨j,_,hj⟩ := mem_map.mp (hverts (covered_image _ g i (hs t i)))
    exact ⟨j,hj⟩
  let g₀ : Fin (ord t) ↪ Fin m := ⟨fun i => (hc i).choose,fun i j hij => g.injective
    (((hc i).choose_spec).symm.trans ((congrArg f hij).trans (hc j).choose_spec))⟩
  have hg : g₀.trans f.toEmbedding = g := Function.Embedding.ext fun i => (hc i).choose_spec
  let K₀ := (pattern t).image (relabel g₀)
  have hmap : K₀.map (edgeMap f) = (pattern t).image (relabel g) := by
    dsimp only [K₀]
    rw [image_comp,hg]
  refine ⟨K₀,(MomentMap.mem_copies _ _).mpr ⟨g₀,rfl⟩,hmap,?_⟩
  apply (Finset.map_subset_map (f := f.toEmbedding)).mp
  simpa [← vertices_map, hmap] using hverts

private def choiceVertices {k : ℕ} {e : Edge (Fin k)} :
    Choice (families ord pattern k) e → Finset (Fin k)
  | .inl _ => ∅
  | .inr x => edgeVertices x.2.val

abbrev LocalChoice {k : ℕ} (B : Finset (Fin k)) (e : Edge (Fin k)) :=
  {d : Choice (families ord pattern k) e // choiceVertices ord pattern d ⊆ B}

private def pushLocal (f : Fin m ↪o Fin n) (B : Finset (Fin m)) (e : Edge (Fin m)) :
    LocalChoice ord pattern B e →
      LocalChoice ord pattern (B.map f.toEmbedding) (edgeMap f e)
  | ⟨.inl b,_⟩ => ⟨.inl b,empty_subset _⟩
  | ⟨.inr ⟨t,K⟩,hx⟩ =>
    ⟨.inr ⟨t,⟨K.val.map (edgeMap f),mem_filter.mpr
      ⟨copy_maps ord pattern f (mem_filter.mp K.property).1,
       mem_map_of_mem _ (mem_filter.mp K.property).2⟩⟩⟩,by
      change edgeVertices (K.val.map (edgeMap f)) ⊆ _
      rw [vertices_map,Finset.map_subset_map]
      exact hx⟩

private theorem pushLocal_injective (f : Fin m ↪o Fin n) (B : Finset (Fin m)) (e : Edge (Fin m)) :
    Function.Injective (pushLocal ord pattern f B e) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ he
  apply Subtype.ext
  have hh := congrArg Subtype.val he
  rcases x with b | ⟨t,K⟩ <;> rcases y with c | ⟨u,L⟩
  · exact congrArg Sum.inl (Sum.inl.inj hh)
  · contradiction
  · contradiction
  · have hs := Sum.inr.inj hh
    have htu : t = u := congrArg Sigma.fst hs
    subst u
    have heq := eq_of_heq (Sigma.mk.inj hs).2
    have eqKL : K = L := Subtype.ext (Finset.map_injective (edgeMap f) (congrArg Subtype.val heq))
    cases eqKL; rfl

/-- The local choice space for a root is unchanged by adding unused ambient
vertices. The bijection preserves the forced/baseline tag and the copy type. -/
def localEquiv (hs : Spans ord pattern) (f : Fin m ↪o Fin n) (B : Finset (Fin m))
    (e : Edge (Fin m)) :
    LocalChoice ord pattern B e ≃ LocalChoice ord pattern (B.map f.toEmbedding) (edgeMap f e) :=
  Equiv.ofBijective (pushLocal ord pattern f B e) ⟨pushLocal_injective ord pattern f B e,by
    rintro ⟨c,hc⟩
    rcases c with b | ⟨t,K⟩
    · exact ⟨⟨.inl b, empty_subset _⟩,rfl⟩
    · obtain ⟨K₀,hK₀,heq,hv⟩ := copy_descends ord pattern hs f (mem_filter.mp K.property).1 hc
      have hroot := (mem_filter.mp K.property).2
      rw [← heq] at hroot
      have he : e ∈ K₀ := (Finset.mem_map' (edgeMap f)).mp hroot
      refine ⟨⟨.inr ⟨t,⟨K₀,mem_filter.mpr ⟨hK₀,he⟩⟩⟩, hv⟩,?_⟩
      apply Subtype.ext
      apply congrArg Sum.inr
      apply congrArg (Sigma.mk t)
      exact Subtype.ext heq⟩

private theorem zero_iff_local (d : Diagram (families ord pattern n) F) :
    externalCount d = 0 ↔ ∀ e, choiceVertices ord pattern (d e) ⊆ edgeVertices F := by
  have hi : insertionVertices d = univ.biUnion (fun e : F => choiceVertices ord pattern (d e)) := by
    unfold insertionVertices
    apply biUnion_congr rfl
    intro e _
    cases d e <;> rfl
  simp [externalCount,hi,sdiff_eq_empty_iff_subset]

private def localize (F : Finset (Edge (Fin n))) :
    Stratum ord pattern F 0 ≃ ((e : F) → LocalChoice ord pattern (edgeVertices F) e.val) where
  toFun d e := ⟨d.val e,(zero_iff_local ord pattern d.val).mp d.property e⟩
  invFun u := ⟨fun e => (u e).val,(zero_iff_local ord pattern _).mpr (fun e => (u e).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An actual bijection between the diagrams with no external vertices on
a fixed base graph and those on its copy inside any larger ambient set. -/
def zeroEquiv (hs : Spans ord pattern) (f : Fin m ↪o Fin n) (S : Finset (Edge (Fin m))) :
    Stratum ord pattern S 0 ≃ Stratum ord pattern (S.map (edgeMap f)) 0 := by
  refine (localize ord pattern S).trans (Equiv.trans ?_ (localize ord pattern _).symm)
  apply Equiv.piCongr (S.equivMap (edgeMap f))
  intro e
  rw [vertices_map]
  exact localEquiv ord pattern hs f _ _

/-- The transported choice has the same exact scalar, color indicator and
pilot product when the colors and pilots are pulled back along the embedding. -/
private theorem push_value (f : Fin m ↪o Fin n) (B : Finset (Fin m)) (e : Edge (Fin m))
    (q : ℕ) (β : Fin h → ℝ) (c : Fin n → Fin q) (z : Fourier.Cube (Edge (Fin n)))
    (x : LocalChoice ord pattern B e) :
    value ord β c z (pushLocal ord pattern f B e x).val =
      value ord β (c ∘ f) (z ∘ edgeMap f) x.val := by
  rcases x with ⟨b | ⟨t,K⟩,hb⟩
  · cases b <;> rfl
  · simp only [pushLocal,value,scalar,indicator,forced,pilots,Bool.false_eq_true,if_false]
    have hp : (∏ x ∈ (K.val.map (edgeMap f)).erase (edgeMap f e), Fourier.sign (z x)) =
        ∏ x ∈ K.val.erase e, Fourier.sign (z (edgeMap f x)) := by
      rw [← map_erase (edgeMap f) K.val e, Finset.prod_map]
    rw [hp]
    rfl

/-- Express the exact sum of all zero-external products using only the
choices available within the fixed base graph. -/
private theorem local_sum (S : Finset (Edge (Fin n))) (q : ℕ) (β : Fin h → ℝ)
    (c : Fin n → Fin q) (z : Fourier.Cube (Edge (Fin n))) :
    (∑ d : Stratum ord pattern S 0, ∏ e : S, value ord β c z (d.val e)) =
      ∏ e : S, ∑ x : LocalChoice ord pattern (edgeVertices S) e.val, value ord β c z x.val := by
  rw [Fintype.prod_sum]
  exact (localize ord pattern S).sum_comp (fun u => ∏ e : S, value ord β c z (u e).val)

/-- The labeled sum underlying the raw moment is exactly unchanged by
enlarging the ambient graph once it is restricted to zero external vertices. -/
theorem zero_sum_transport (hs : Spans ord pattern) (f : Fin m ↪o Fin n)
    (S : Finset (Edge (Fin m))) (q : ℕ) (β : Fin h → ℝ) (c : Fin n → Fin q)
    (z : Fourier.Cube (Edge (Fin n))) :
    (∑ d : Stratum ord pattern (S.map (edgeMap f)) 0, ∏ e : S.map (edgeMap f),
      value ord β c z (d.val e)) =
    ∑ d : Stratum ord pattern S 0, ∏ e : S, value ord β (c ∘ f) (z ∘ edgeMap f) (d.val e) := by
  rw [local_sum,local_sum,vertices_map]
  let g (e : S.map (edgeMap f)) := ∑ x : LocalChoice ord pattern
    ((edgeVertices S).map f.toEmbedding) e.val, value ord β c z x.val
  change (∏ e, g e) = _
  rw [← (S.equivMap (edgeMap f)).prod_comp g]
  apply prod_congr rfl
  intro e _
  let v (x : LocalChoice ord pattern ((edgeVertices S).map f.toEmbedding) (edgeMap f e.val)) :=
    value ord β c z x.val
  change (∑ x, v x) = _
  rw [← (localEquiv ord pattern hs f (edgeVertices S) e.val).sum_comp v]
  exact sum_congr rfl fun x _ => push_value ord pattern f _ _ q β c z x

end Transport
end PlantedColoring.PatternCount
