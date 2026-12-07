import PlantedColoring.Switching

/-! Sampling independent edges conditional on the colors, pilot signs and
vertex signs. A Boolean coordinate equal to false denotes a present edge. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.GraphLaw
open PlantedColoring.Fourier

def weight (m : ℝ) (b : Bool) := (1 + sign b * m) / 2

private theorem nonneg_weight {m : ℝ} (h : |m| ≤ 1) (b : Bool) : 0 ≤ weight m b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  cases b <;> simp [weight, sign] <;> linarith

private theorem weight_total (m : ℝ) : (∑ b : Bool, weight m b) = 1 := by
  norm_num [Fintype.univ_bool, weight, sign]
  ring

private theorem weight_mean (m : ℝ) : (∑ b : Bool, weight m b * sign b) = m := by
  norm_num [Fintype.univ_bool, weight, sign]
  ring

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Independent edge signs with the prescribed conditional means. -/
def independent (m : E → ℝ) (h : ∀ e, |m e| ≤ 1) : Law E where
  mass x := ∏ e, weight (m e) (x e)
  nonnegative x := Finset.prod_nonneg fun e _ => nonneg_weight (h e) (x e)
  total := by rw [← Fintype.prod_sum]; simp_rw [weight_total]; simp

theorem independent_moment (m : E → ℝ) (h : ∀ e, |m e| ≤ 1) (S : Finset E) :
    moment (independent m h) S = ∏ e ∈ S, m e := by
  classical
  unfold moment mean character independent
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool)
    (fun e b => weight (m e) b * (if e ∈ S then sign b else 1))]
  have hw (e : E) : (∑ b, weight (m e) b * (if e ∈ S then sign b else 1)) =
      if e ∈ S then m e else 1 := by
    by_cases he : e ∈ S
    · simpa only [if_pos he] using weight_mean (m e)
    · simpa only [if_neg he, mul_one] using weight_total (m e)
  simp_rw [hw]
  simp

/-- Mix a family of edge laws with an arbitrary finite probability distribution. -/
def mixture {A : Type*} [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (P : A → Law E) : Law E where
  mass x := ∑ a, p a * (P a).mass x
  nonnegative x := Finset.sum_nonneg fun a _ => mul_nonneg (hp a) ((P a).nonnegative x)
  total := by rw [Finset.sum_comm]; simpa only [← Finset.mul_sum, Law.total, mul_one]

theorem mixture_moment {A : Type*} [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (P : A → Law E) (S : Finset E) :
    moment (mixture p hp h1 P) S = ∑ a, p a * moment (P a) S := by
  unfold moment mean mixture
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

abbrev Edge (V : Type*) [LT V] := {e : V × V // e.1 < e.2}

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Read the edge coordinates as an ordinary simple graph. -/
def graph (x : Cube (Edge V)) : SimpleGraph V where
  Adj u v := (∃ h : u < v, x ⟨(u,v),h⟩ = false) ∨ (∃ h : v < u, x ⟨(v,u),h⟩ = false)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact (lt_irrefl v h)⟩

def switchedMean (m : Edge V → ℝ) (σ : V → Bool) (e : Edge V) :=
  m e * (sign (σ e.val.1) * sign (σ e.val.2))

private theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

omit [Fintype V] in
theorem switchedMean_bounded {m : Edge V → ℝ} (hm : ∀ e, |m e| ≤ 1) (σ : V → Bool) :
    ∀ e, |switchedMean m σ e| ≤ 1 := by
  intro e
  simpa [switchedMean, abs_mul, sign_abs] using hm e

/-- Given the latent data, sample independent switched edges. -/
def conditional (m : Edge V → ℝ) (hm : ∀ e, |m e| ≤ 1) (σ : V → Bool) :
    Law (Edge V) := independent _ (switchedMean_bounded hm σ)

private theorem forced_absence {m : Edge V → ℝ} {hm : ∀ e, |m e| ≤ 1} {σ : V → Bool}
    {x : Cube (Edge V)} (hx : (conditional m hm σ).mass x ≠ 0) (e : Edge V)
    (hm' : m e = -1) (hs : σ e.val.1 = σ e.val.2) : x e ≠ false := by
  intro hb
  apply hx
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  change weight (switchedMean m σ e) (x e) = 0
  rw [hb]
  unfold switchedMean
  rw [hm', hs]
  cases σ e.val.2 <;> norm_num [weight, sign]

/-- Every graph of positive mass is colorable by the original color and the vertex sign. -/
theorem conditional_support {q : ℕ} (c : V → Fin q) (m : Edge V → ℝ)
    (hm : ∀ e, |m e| ≤ 1) (forced : ∀ e : Edge V, c e.val.1 = c e.val.2 → m e = -1)
    (σ : V → Bool) (x : Cube (Edge V)) (hx : (conditional m hm σ).mass x ≠ 0) :
    (graph x).Colorable (2*q) := by
  let col : (graph x).Coloring (Fin q × Bool) := SimpleGraph.Coloring.mk
    (fun v => (c v, σ v)) (by
      intro u v ha he
      have hc : c u = c v := congrArg Prod.fst he
      have hs : σ u = σ v := congrArg Prod.snd he
      rcases ha with ⟨h, he'⟩ | ⟨h,he'⟩
      · exact forced_absence hx ⟨(u,v),h⟩ (forced _ hc) hs he'
      · exact forced_absence hx ⟨(v,u),h⟩ (forced _ hc.symm) hs.symm he')
  simpa [Fintype.card_prod, Nat.mul_comm] using col.colorable

/-- Choose the latent value uniformly, then sample its conditional law. -/
def average {A : Type*} [Fintype A] [Nonempty A] (P : A → Law E) : Law E :=
  mixture (fun _ => (Fintype.card A : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [Fintype.card_ne_zero]) P

theorem average_moment {A : Type*} [Fintype A] [Nonempty A] (P : A → Law E) (S : Finset E) :
    moment (average P) S = (∑ a, moment (P a) S) / (Fintype.card A : ℝ) := by
  unfold average
  rw [mixture_moment, ← Finset.mul_sum, div_eq_inv_mul]

private theorem average_support {A : Type*} [Fintype A] [Nonempty A]
    (P : A → Law E) (x : Cube E) (hx : (average P).mass x ≠ 0) :
    ∃ a, (P a).mass x ≠ 0 := by
  by_contra! h
  apply hx
  simp [average, mixture, h]

def endpoints (S : Finset (Edge V)) : List (V × V) := S.toList.map Subtype.val

theorem conditional_moment (m : Edge V → ℝ) (hm : ∀ e, |m e| ≤ 1) (σ : V → Bool)
    (S : Finset (Edge V)) :
    moment (conditional m hm σ) S = (∏ e ∈ S, m e) * Switching.factor σ (endpoints S) := by
  rw [conditional, independent_moment]
  simp only [switchedMean, Finset.prod_mul_distrib, Switching.factor, endpoints, List.map_map]
  rw [Finset.prod_map_toList]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]

/-- The moment formula after averaging over the final random vertex signs. -/
theorem averaged_switching (m : Edge V → ℝ) (hm : ∀ e, |m e| ≤ 1) (S : Finset (Edge V)) :
    moment (average (conditional m hm)) S =
    if ∀ v, Even (Switching.degree (endpoints S) v) then ∏ e ∈ S, m e else 0 := by
  rw [average_moment]
  simp_rw [conditional_moment]
  simpa only [uniform, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    using Switching.switched_moment (endpoints S) (∏ e ∈ S, m e)

def clip (u : ℝ) := max (-1) (min 1 u)

private theorem clip_bound (u : ℝ) : |clip u| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Each member of the supplied copy family is one edge set in the complete graph. -/
def insertion {H : Type*} (q : ℕ) (order : H → ℕ)
    (copies : H → Finset (Finset (Edge V))) (t : H) (e : Edge V) (z : Cube (Edge V)) : ℝ :=
  (q : ℝ) ^ (1 - (order t : ℤ)) *
    ∑ F ∈ (copies t).filter (e ∈ ·), ∏ g ∈ F.erase e, sign (z g)

def raw {H : Type*} [Fintype H] {q : ℕ} (c : V → Fin q)
    (z : Cube (Edge V)) (order : H → ℕ) (copies : H → Finset (Finset (Edge V)))
    (β : H → ℝ) (e : Edge V) : ℝ :=
  if c e.val.1 = c e.val.2 then -1 else
    (1/2 : ℝ) * sign (z e) + ∑ t, β t * insertion q order copies t e z

/-- The complete generative law, for any supplied insertion families and coefficients. -/
def planted {H : Type*} [Fintype H] (q : ℕ) [NeZero q]
    (order : H → ℕ) (copies : H → Finset (Finset (Edge V))) (β : H → ℝ) : Law (Edge V) :=
  average fun a : (V → Fin q) × Cube (Edge V) =>
    average (conditional (fun e => clip (raw a.1 a.2 order copies β e)) (fun _ => clip_bound _))

theorem planted_colorable {H : Type*} [Fintype H] (q : ℕ) [NeZero q]
    (order : H → ℕ) (copies : H → Finset (Finset (Edge V))) (β : H → ℝ)
    (x : Cube (Edge V)) (hx : (planted q order copies β).mass x ≠ 0) :
    (graph x).Colorable (2*q) := by
  obtain ⟨⟨c,z⟩, ha⟩ := average_support _ _ hx
  obtain ⟨σ, hs⟩ := average_support _ _ ha
  apply conditional_support c _ _ _ σ x hs
  intro e he
  norm_num [clip, raw, he]

theorem planted_moment {H : Type*} [Fintype H] (q : ℕ) [NeZero q]
    (order : H → ℕ) (copies : H → Finset (Finset (Edge V))) (β : H → ℝ)
    (S : Finset (Edge V)) :
    moment (planted q order copies β) S =
    if ∀ v, Even (Switching.degree (endpoints S) v) then
      (∑ a : (V → Fin q) × Cube (Edge V), ∏ e ∈ S, clip (raw a.1 a.2 order copies β e)) /
        (Fintype.card ((V → Fin q) × Cube (Edge V)) : ℝ)
    else 0 := by
  rw [planted, average_moment]
  simp_rw [averaged_switching]
  split <;> simp_all

end PlantedColoring.GraphLaw
