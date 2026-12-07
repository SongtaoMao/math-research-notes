import PlantedColoring.GraphLaw

import PlantedColoring.DiagramMoments

/-! The actual edge law expands over its finite choices of forced edges, single pilots,
and inserted edge sets. Evaluation uses independent colors and a shared pilot array. -/
noncomputable section
open scoped BigOperators Classical
namespace PlantedColoring.RawExpansion
open PlantedColoring.Fourier (Cube sign)
open PlantedColoring.GraphLaw (Edge)
open PlantedColoring.DiagramMoments

variable {V H : Type*} [Fintype V] [LinearOrder V] [Fintype H]

abbrev Copies (V : Type*) [LT V] (H : Type*) := H → Finset (Finset (Edge V))

/-- False and true stand for a forced and a single-pilot edge. Each remaining choice is
one actual distinct inserted edge set containing the chosen root. -/
abbrev Choice (copies : Copies V H) (e : Edge V) :=
  Bool ⊕ (Σ t : H, {K // K ∈ (copies t).filter (e ∈ ·)})

def forced {copies : Copies V H} {e : Edge V} : Choice copies e → Bool
  | .inl false => true
  | _ => false

def scalar {copies : Copies V H} {e : Edge V} (q : ℕ) (order : H → ℕ) (β : H → ℝ) :
    Choice copies e → ℝ
  | .inl false => -1
  | .inl true => 1/2
  | .inr x => β x.1 * (q : ℝ) ^ (1 - (order x.1 : ℤ))

def pilots {copies : Copies V H} {e : Edge V} : Choice copies e → Finset (Edge V)
  | .inl false => ∅
  | .inl true => {e}
  | .inr x => x.2.1.erase e

def indicator {q : ℕ} {copies : Copies V H} {e : Edge V} (c : V → Fin q)
    (d : Choice copies e) : ℝ :=
  if forced d then (if c e.1.1 = c e.1.2 then 1 else 0)
  else (if c e.1.1 = c e.1.2 then 0 else 1)

def value {q : ℕ} {copies : Copies V H} {e : Edge V} (order : H → ℕ) (β : H → ℝ)
    (c : V → Fin q) (z : Cube (Edge V)) (d : Choice copies e) : ℝ :=
  (scalar q order β d * indicator c d) * ∏ p ∈ pilots d, sign (z p)

omit [Fintype V] in
theorem raw_eq_sum (q : ℕ) (order : H → ℕ) (copies : Copies V H) (β : H → ℝ)
    (c : V → Fin q) (z : Cube (Edge V)) (e : Edge V) :
    GraphLaw.raw c z order copies β e = ∑ d : Choice copies e, value order β c z d := by
  by_cases he : c e.1.1 = c e.1.2
  · simp [GraphLaw.raw, he, Fintype.sum_sum_type, Fintype.univ_bool,
      value, scalar, indicator, forced, pilots]
  · simp [GraphLaw.raw, he, GraphLaw.insertion, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.univ_bool, value, scalar, indicator, forced, pilots, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro t _
    exact (Finset.sum_attach _ (fun K : Finset (Edge V) => β t * ((q : ℝ) ^ (1 - (order t : ℤ)) *
      ∏ g ∈ K.erase e, sign (z g)))).symm

/-- An insertion contributes exactly its order minus one to the exponent; the other two
edge choices contribute zero. -/
def choiceCost {copies : Copies V H} {e : Edge V} (order : H → ℕ) : Choice copies e → ℕ
  | .inl _ => 0
  | .inr x => order x.1 - 1

omit [Fintype V] [Fintype H] in
theorem scalar_bound {copies : Copies V H} {e : Edge V} (q : ℕ) (hq : 0 < q)
    (order : H → ℕ) (ho : ∀ t, 1 ≤ order t) (β : H → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hb : ∀ t, |β t| ≤ M) (d : Choice copies e) :
    |scalar q order β d| ≤ M / (q : ℝ) ^ choiceCost order d := by
  rcases d with (_ | _) | ⟨t,K⟩
  · simpa [scalar, choiceCost] using hM
  · norm_num [scalar, choiceCost]; linarith
  · have hcast : 1 - (order t : ℤ) = -((order t - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (ho t)]; simp
    have hpos : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [scalar, choiceCost, abs_mul, hcast, zpow_neg, zpow_natCast, abs_inv,
      abs_of_nonneg (pow_pos hpos _).le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hb t) (by positivity)

abbrev Diagram (copies : Copies V H) (S : Finset (Edge V)) := (e : S) → Choice copies e.val

omit [Fintype V] in
/-- The full product of raw edge means as a sum over actual labeled diagrams. -/
theorem product_raw_eq_sum (q : ℕ) (order : H → ℕ) (copies : Copies V H) (β : H → ℝ)
    (c : V → Fin q) (z : Cube (Edge V)) (S : Finset (Edge V)) :
    (∏ e ∈ S, GraphLaw.raw c z order copies β e) =
      ∑ d : Diagram copies S, ∏ e : S, value order β c z (d e) := by
  rw [← Finset.prod_coe_sort]
  simp_rw [raw_eq_sum q order copies β c z]
  exact Fintype.prod_sum (fun (e : S) (d : Choice copies e.val) => value order β c z d)

/-- Exact occurrence count of each pilot in a choice of rooted copies and singletons. -/
def multiplicity {copies : Copies V H} {S : Finset (Edge V)} (d : Diagram copies S)
    (p : Edge V) : ℕ := ∑ e : S, if p ∈ pilots (d e) then 1 else 0

def localFactor {q : ℕ} {copies : Copies V H} {S : Finset (Edge V)}
    (order : H → ℕ) (β : H → ℝ) (d : Diagram copies S) (c : V → Fin q) : ℝ :=
  ∏ e : S, scalar q order β (d e) * indicator c (d e)

omit [Fintype H] in
theorem diagram_factorization {q : ℕ} {copies : Copies V H} {S : Finset (Edge V)}
    (order : H → ℕ) (β : H → ℝ) (d : Diagram copies S) (c : V → Fin q) (z : Cube (Edge V)) :
    (∏ e : S, value order β c z (d e)) =
      localFactor order β d c * pilotProduct (multiplicity d) z := by
  simp only [value, Finset.prod_mul_distrib, localFactor, pilotProduct, multiplicity,
    ← Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.prod_comm]
  simp

private theorem avg_inst {A : Type*} (a b : Fintype A) (f : A → ℝ) :
    @avg A a f = @avg A b f := by rw [Subsingleton.elim a b]

theorem avg_sum {A I : Type*} [Fintype A] [Fintype I] (f : I → A → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Averaging the actual raw product removes exactly the diagrams with an odd pilot;
the remaining terms retain their exact color expectations and scalar coefficients. -/
theorem raw_moment_eq_sum (q : ℕ) (order : H → ℕ) (copies : Copies V H) (β : H → ℝ)
    (S : Finset (Edge V)) :
    avg (fun x : (V → Fin q) × Cube (Edge V) => ∏ e ∈ S, GraphLaw.raw x.1 x.2 order copies β e) =
      ∑ d : Diagram copies S, avg (localFactor order β d (q := q)) *
        (if ∀ p, Even (multiplicity d p) then 1 else 0) := by
  simp_rw [product_raw_eq_sum q order copies β, diagram_factorization]
  rw [avg_sum (fun d (x : (V → Fin q) × Cube (Edge V)) =>
    localFactor order β d x.1 * pilotProduct (multiplicity d) x.2)]
  apply Finset.sum_congr rfl
  intro d _
  rw [avg_prod (localFactor order β d (q := q)) (pilotProduct (multiplicity d))]
  congr 1
  convert! pilot_expectation (multiplicity d) using 1
  exact avg_inst _ _ _

section Colors
variable {I U : Type*} [Fintype I]

/-- The graph of actual forced equalities on the local base vertices. -/
def equalGraph (flags : I → Bool) (l r : I → U) : SimpleGraph U where
  Adj x y := x ≠ y ∧ ∃ i, flags i = true ∧
    ((x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i))
  symm := ⟨by
    rintro x y ⟨hn,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨hn.symm, i, hi, Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨hn.symm, i, hi, Or.inl ⟨rfl,rfl⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def extraColors {q : ℕ} (flags : I → Bool) (l r : I → U) (c : U → Fin q) : Prop :=
  ∀ i, flags i = false → c (l i) ≠ c (r i)

omit [Fintype I] in
private theorem respects_flags {q : ℕ} (flags : I → Bool) (l r : I → U) (c : U → Fin q) :
    respects (equalGraph flags l r) c ↔ ∀ i, flags i = true → c (l i) = c (r i) := by
  constructor
  · intro hh i hi
    by_cases he : l i = r i
    · rw [he]
    · exact hh ⟨he, i, hi, Or.inl ⟨rfl,rfl⟩⟩
  · rintro hh x y ⟨_,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hh i hi
    · exact (hh i hi).symm

omit [Fintype V] [Fintype H] in
/-- The actual color factor of any single labeled diagram is its scalar times the forced-graph
mask and all unequal-root requirements, on any local naming of its base vertices. -/
theorem localFactor_colors {q : ℕ} {copies : Copies V H} {S : Finset (Edge V)}
    (order : H → ℕ) (β : H → ℝ) (d : Diagram copies S) (ι : U → V)
    (l r : S → U) (hl : ∀ e, ι (l e) = e.val.val.1) (hr : ∀ e, ι (r e) = e.val.val.2)
    (c : V → Fin q) :
    localFactor order β d c = (∏ e : S, scalar q order β (d e)) *
      colorMask (equalGraph (fun e => forced (d e)) l r)
        (extraColors (fun e => forced (d e)) l r) (fun u => c (ι u)) := by
  rw [localFactor, Finset.prod_mul_distrib]
  congr 1
  let ok (e : S) := if forced (d e) then c (ι (l e)) = c (ι (r e))
    else c (ι (l e)) ≠ c (ι (r e))
  have hi (e : S) : indicator c (d e) = if ok e then 1 else 0 := by
    by_cases ht : forced (d e) = true <;> by_cases h : c (ι (l e)) = c (ι (r e)) <;>
      simp [indicator, ok, ht, ← hl e, ← hr e, h]
  have hc : (∀ e, ok e) ↔ respects (equalGraph (fun e => forced (d e)) l r) (fun u => c (ι u)) ∧
      extraColors (fun e => forced (d e)) l r (fun u => c (ι u)) := by
    rw [respects_flags]
    constructor
    · intro hh
      exact ⟨fun e he => by simpa [ok,he] using hh e, fun e he => by simpa [ok,he] using hh e⟩
    · rintro ⟨h₁,h₂⟩ e
      cases hh : forced (d e)
      · simpa [ok,hh] using h₂ e hh
      · simpa [ok,hh] using h₁ e hh
  simp_rw [hi]
  unfold colorMask
  rw [← hc]
  by_cases h : ∀ e, ok e
  · simp [h]
  · obtain ⟨e, he⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he), if_neg h]

omit [Fintype V] [Fintype H] in
theorem product_scalar_bound {copies : Copies V H} {S : Finset (Edge V)}
    (q : ℕ) (hq : 0 < q) (order : H → ℕ) (ho : ∀ t, 1 ≤ order t)
    (β : H → ℝ) (M : ℝ) (hM : 1 ≤ M) (hb : ∀ t, |β t| ≤ M) (d : Diagram copies S) :
    |∏ e : S, scalar q order β (d e)| ≤ M ^ S.card /
      (q : ℝ) ^ (∑ e : S, choiceCost order (d e)) := by
  rw [Finset.abs_prod]
  have hp := Finset.prod_le_prod (s := Finset.univ) (fun e _ => abs_nonneg _)
    (fun e _ => scalar_bound q hq order ho β M hM hb (d e))
  simpa [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] using hp

end Colors

section Cumulants
variable {J A : Type*} [Fintype J] [Fintype A]

def joint (Y : J → A → ℝ) : ℝ :=
  cumulant (fun b => avg (fun x => ∏ j ∈ b, Y j x))

private def sampleBlock (π : Partition J) (j : J) : π.parts :=
  ⟨π.part j, π.part_mem.2 (Finset.mem_univ _)⟩

/-- Independent repetitions of the underlying experiment realize the block moments of a partition. -/
private theorem copies_average (π : Partition J) (Y : J → A → ℝ) :
    (∏ b ∈ π.parts, avg (fun x => ∏ j ∈ b, Y j x)) =
      avg (fun x : π.parts → A => ∏ j, Y j (x (sampleBlock π j))) := by
  have split (x : π.parts → A) : (∏ j, Y j (x (sampleBlock π j))) =
      ∏ b : π.parts, ∏ j ∈ b.val, Y j (x b) := by
    let g := fun j => Y j (x (sampleBlock π j))
    have hf := Finset.prod_biUnion (f := g) π.supIndep.pairwiseDisjoint
    simp only [π.biUnion_parts, id_eq] at hf
    change (∏ j, g j) = _
    calc
      _ = ∏ b ∈ π.parts, ∏ j ∈ b, g j := hf
      _ = ∏ b : π.parts, ∏ j ∈ b.val, g j := (Finset.prod_coe_sort _ _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro b _
        apply Finset.prod_congr rfl
        intro j hj
        have hb : sampleBlock π j = b := Subtype.ext (π.part_eq_of_mem b.property hj)
        simp [g, hb]
  simp_rw [split]
  calc
    _ = ∏ b : π.parts, avg (fun x => ∏ j ∈ b.val, Y j x) := (Finset.prod_coe_sort _ _).symm
    _ = _ := by
      convert! (avg_pi (fun (b : π.parts) (x : A) => ∏ j ∈ b.val, Y j x)).symm using 1
      exact avg_inst _ _ _

/-- Genuine multilinearity of the partition-defined joint cumulant for finite families. -/
theorem joint_sum {D : J → Type*} [∀ j, Fintype (D j)] (Y : (j : J) → D j → A → ℝ) :
    joint (fun j x => ∑ d, Y j d x) =
      ∑ d : (j : J) → D j, joint (fun j x => Y j (d j) x) := by
  unfold joint cumulant
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  simp_rw [copies_average, Fintype.prod_sum (fun j d => Y j d _)]
  rw [← Finset.mul_sum]
  congr 1
  exact avg_sum _

/-- For a family of actual edge products on a shared graph, expand the joint cumulant over
one actual choice per root before using cancellation, parity or rank. -/
theorem raw_joint_eq_sum (q : ℕ) (order : H → ℕ) (copies : Copies V H) (β : H → ℝ)
    (S : J → Finset (Edge V)) :
    joint (fun j (x : (V → Fin q) × Cube (Edge V)) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 order copies β e) =
    ∑ d : (j : J) → Diagram copies (S j),
      joint (fun j (x : (V → Fin q) × Cube (Edge V)) =>
        localFactor order β (d j) x.1 * pilotProduct (multiplicity (d j)) x.2) := by
  simp_rw [product_raw_eq_sum q order copies β, diagram_factorization]
  exact joint_sum _

section Restriction
variable {W V' C P : Type*} [Fintype V'] [Fintype W] [Fintype C] [Nonempty C]
  [Fintype P] {U : J → Type*} [∀ j, Fintype (U j)]

private theorem avg_equiv {B D : Type*} [Fintype B] [Fintype D]
    (e : B ≃ D) (f : D → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp f, Fintype.card_congr e]

private def coordinates (i : W ↪ V') :
    (V' → C) ≃ (W → C) × (↑(Set.range i)ᶜ → C) :=
  let g := (Equiv.sumCongr (Equiv.ofInjective i i.injective)
    (Equiv.refl (↑(Set.range i)ᶜ))).trans (Equiv.Set.sumCompl (Set.range i))
  (g.symm.arrowCongr (Equiv.refl C)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Restricting a uniform coloring along any injective set of vertex labels is exactly uniform. -/
theorem avg_restriction (i : W ↪ V') (f : (W → C) → ℝ) :
    avg (fun c : V' → C => f (fun u => c (i u))) = avg f := by
  let e := coordinates (C := C) i
  change avg (fun c => f ((e c).1)) = _
  refine (avg_equiv e (fun x => f x.1)).trans ?_
  have hh := avg_prod f (fun _ : ↑(Set.range i)ᶜ → C => (1 : ℝ))
  simpa only [mul_one, avg_one] using hh

/-- A block of component factors on disjoint embedded base vertex sets has the same joint
moment as independent local color arrays and the original shared pilot array. -/
theorem joint_local_blocks (i : (Σ j, U j) ↪ V')
    (f : (j : J) → (U j → C) → ℝ) (m : J → P → ℕ) :
    joint (fun j (x : (V' → C) × Cube P) =>
      f j (fun u => x.1 (i ⟨j,u⟩)) * pilotProduct (m j) x.2) = cumulant (blockMoment f m) := by
  unfold joint
  congr 1
  funext b
  unfold blockMoment
  simp only [Finset.prod_mul_distrib]
  let p := fun z : Cube P => ∏ j ∈ b, pilotProduct (m j) z
  let g := fun (c : (j : J) → U j → C) => ∏ j ∈ b, f j (c j)
  let u := Equiv.piCurry (fun j (_ : U j) => C)
  rw [avg_prod (fun c : V' → C => ∏ j ∈ b, f j (fun z => c (i ⟨j,z⟩))) p, avg_prod g p]
  congr 1
  exact (avg_restriction i (fun c => g (u c))).trans ((avg_inst _ _ _).trans (avg_equiv u g))

private theorem joint_congr_instances {B D : Type*} (i j : Fintype B) (a b : Fintype D)
    {Y Z : B → D → ℝ} (h : Y = Z) : @joint B D i a Y = @joint B D j b Z := by
  rw [Subsingleton.elim i j, Subsingleton.elim a b, h]

/-- The local color function of a concrete diagram under the supplied vertex names. -/
def baseColor {W : Type*} {q : ℕ} {copies : Copies V H} {S : Finset (Edge V)}
    (order : H → ℕ) (β : H → ℝ) (d : Diagram copies S) (l r : S → W)
    (c : W → Fin q) : ℝ :=
  (∏ e : S, scalar q order β (d e)) *
    colorMask (equalGraph (fun e => forced (d e)) l r) (extraColors (fun e => forced (d e)) l r) c

/-- Expand the actual raw joint cumulant into the very local-color, shared-pilot block moments
to which the diagram estimates apply. Each embedding witnesses disjointness of base components. -/
theorem raw_joint_local_expansion {q : ℕ} [NeZero q]
    (order : H → ℕ) (copies : Copies V H) (β : H → ℝ) (S : J → Finset (Edge V))
    (i : (Σ j, U j) ↪ V) (l r : (j : J) → S j → U j)
    (hl : ∀ (j : J) (e : S j), i ⟨j,l j e⟩ = e.val.val.1)
    (hr : ∀ (j : J) (e : S j), i ⟨j,r j e⟩ = e.val.val.2) :
    joint (fun j (x : (V → Fin q) × Cube (Edge V)) =>
      ∏ e ∈ S j, GraphLaw.raw x.1 x.2 order copies β e) =
      ∑ d : (j : J) → Diagram copies (S j), cumulant (blockMoment
        (fun j => baseColor (q := q) order β (d j) (l j) (r j)) (fun j => multiplicity (d j))) := by
  refine (raw_joint_eq_sum q order copies β S).trans (Finset.sum_congr rfl ?_)
  intro d _
  let f (j : J) : (U j → Fin q) → ℝ := baseColor order β (d j) (l j) (r j)
  have he (j : J) (c : V → Fin q) : localFactor order β (d j) c = f j (fun u => c (i ⟨j,u⟩)) :=
    localFactor_colors order β (d j) (fun u => i ⟨j,u⟩) (l j) (r j) (hl j) (hr j) c
  refine Eq.trans ?_ (joint_local_blocks i f (fun j => multiplicity (d j)))
  have hfun : (fun j (x : (V → Fin q) × Cube (Edge V)) =>
      localFactor order β (d j) x.1 * pilotProduct (multiplicity (d j)) x.2) =
      (fun j (x : (V → Fin q) × Cube (Edge V)) =>
      f j (fun u => x.1 (i ⟨j,u⟩)) * pilotProduct (multiplicity (d j)) x.2) :=
    funext fun j => funext fun x => congrArg (fun y => y * pilotProduct (multiplicity (d j)) x.2) (he j x.1)
  exact joint_congr_instances _ _ _ _ hfun

end Restriction
end Cumulants
end PlantedColoring.RawExpansion
