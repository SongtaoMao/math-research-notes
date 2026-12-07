import PlantedColoring.Refutation

import PlantedColoring.MomentMap

import PlantedColoring.Regime

import PlantedColoring.Catalogue

/-! Uniform quantifiers for Theorem 1.1. The selected law is independent of
the degree sequence; it is supported on colorable graphs at every size. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlantedColoring.MainTheorem
open GraphLaw Fourier DegreeBound GraphCount Regime Calibration MomentMap

def paletteSize (k : ℕ) := max 1 (k/2)
instance (k : ℕ) : NeZero (paletteSize k) := ⟨by unfold paletteSize; omega⟩

private theorem palette_eq {k : ℕ} (h : 2 ≤ k) : paletteSize k = k/2 := by
  unfold paletteSize; omega

private def emptyLaw (n : ℕ) : Law (Edge (Fin n)) where
  mass x := if x = (fun _ => true) then 1 else 0
  nonnegative x := by split <;> norm_num
  total := by simp

def witness {r : ℕ} (ord : Fin r → ℕ) (pattern : (i : Fin r) → Finset (Edge (Fin (ord i))))
    (β : Params r) (n k : ℕ) : Law (Edge (Fin n)) :=
  if 2 ≤ k then planted (paletteSize k) ord (families ord pattern n) β else emptyLaw n

theorem witness_support {r : ℕ} (ord : Fin r → ℕ) (pattern : (i : Fin r) → Finset (Edge (Fin (ord i))))
    (β : Params r) (n k : ℕ) (hk : 0 < k) (x : Cube (Edge (Fin n)))
    (hx : 0 < (witness ord pattern β n k).mass x) : (graph x).Colorable k := by
  by_cases h : 2 ≤ k
  · have hp := planted_colorable (paletteSize k) ord (families ord pattern n) β x
      (show (planted (paletteSize k) ord (families ord pattern n) β).mass x ≠ 0 by
        simpa only [witness,if_pos h] using hx.ne')
    exact hp.mono (by rw [palette_eq h]; omega)
  · have h' : x = (fun _ => true) := by
      by_contra hh
      simp [witness,h,emptyLaw,hh] at hx
    subst x
    exact ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0,hk⟩) (by
      intro u v h
      rcases h with ⟨_,hv⟩ | ⟨_,hv⟩ <;> contradiction)⟩

abbrev Laws := (n k : ℕ) → Law (Edge (Fin n))

/-- The law precedes the degree quantifier. Convergence is uniform over the
entire admissible interval, with no choice of a subsequence of colors. -/
def Conclusion (ε : ℝ) : Prop :=
  ∃ P : Laws,
    (∀ n k, 0 < k → ∀ x, 0 < (P n k).mass x → (graph x).Colorable k) ∧
    ∀ D : ℕ → ℕ, admissible D → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ k, inRange ε n k →
        |uniform (fun x => (projected (P n k) (D n) x)^2)-1| < δ

/-- Choose one calibrated vector for each pair (n,k), then invoke the
uniform per-graph estimate for that same choice at every admissible degree. -/
theorem assemble {r : ℕ} (ord : Fin r → ℕ) (pattern : (i : Fin r) → Finset (Edge (Fin (ord i))))
    (sample : (n : ℕ) → Fin r → Finset (Edge (Fin n))) {ε : ℝ} (hε : 0 < ε)
    (cal : ∃ R : Params r, (∀ i, 0 < R i) ∧ ∀ᶠ n in atTop, ∀ k, inRange ε n k →
      ∃ β ∈ Set.Icc (-R) R, normalized ord pattern (k/2) (sample n) β = 0)
    (estimate : ∀ R : Params r, (∀ i, 0 < R i) → ∀ D : ℕ → ℕ, admissible D →
      ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ n in atTop, ∀ k, inRange ε n k → ∀ β ∈ Set.Icc (-R) R,
        normalized ord pattern (k/2) (sample n) β = 0 →
        ∀ S ∈ nonconstantFamily (E := Edge (Fin n)) (D n),
          |moment (planted (paletteSize k) ord (families ord pattern n) β) S| ≤
          Real.exp (A*(S.card:ℝ)*Real.log (A*(S.card:ℝ)) -
            (1+ε)*((vertices S).card:ℝ)*logSize n/2)) : Conclusion ε := by
  classical
  obtain ⟨R,hR,hcal⟩ := cal
  let good (n k : ℕ) (β : Params r) :=
    β ∈ Set.Icc (-R) R ∧ normalized ord pattern (k/2) (sample n) β = 0
  let beta (n k : ℕ) := if h : ∃ β, good n k β then h.choose else 0
  let P (n k : ℕ) := witness ord pattern (beta n k) n k
  refine ⟨P, fun n k hk => witness_support ord pattern (beta n k) n k hk, ?_⟩
  intro D hD
  obtain ⟨A,hA,hm⟩ := estimate R hR D hD
  apply Refutation.uniform_projection (inRange ε) P D hA hε hD
  filter_upwards [hm,hcal,Regime.palette hε] with n hn hc hp
  intro k hk S hS
  have hg : ∃ β, good n k β := hc k hk
  have hb : good n k (beta n k) := by simpa only [beta,dif_pos hg] using hg.choose_spec
  have hq := (hp k hk).1
  have hk2 : 2 ≤ k := by omega
  simpa only [P,witness,if_pos hk2] using hn k hk _ hb.1 hb.2 S hS

private theorem ceil_power {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (⌈(n:ℝ)^a⌉₊ : ℝ) ≤ (n:ℝ)^b := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n h hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have ho : 1 ≤ (n:ℝ)^a := Real.one_le_rpow hn1 ha
  calc
    _ ≤ (n:ℝ)^a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (n:ℝ)^a * 2 := by linarith
    _ ≤ (n:ℝ)^a * (n:ℝ)^(b-a) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← Real.rpow_add hpos,add_sub_cancel]

/-- Monotonicity in k gives the weak-refutation consequence for the full
range k≥n^(1/2+δ), once Theorem 1.1 holds at smaller color counts. -/
theorem extend_to_larger_colors (main : ∀ ε : ℝ, 0 < ε → ε < 1/12 → Conclusion ε)
    {δ : ℝ} (hδ : 0 < δ) (k D : ℕ → ℕ) (hD : admissible D)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ (c : (n : ℕ) → Finset (Edge (Fin n)) → ℝ) (B : ℝ),
      ∀ᶠ n in atTop,
        uniform (expansion (degreeFamily (D n)) (c n)) = 0 ∧
        uniform (fun x => (expansion (degreeFamily (D n)) (c n) x)^2) ≤ B ∧
        ∀ x, (graph x).Colorable (k n) → 1 ≤ expansion (degreeFamily (D n)) (c n) x := by
  let ε := min (δ/2) (1/24)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have heδ : ε < δ := (min_le_left ..).trans_lt (by linarith)
  have he12 : ε < 1/12 := (min_le_right ..).trans_lt (by norm_num)
  let k₀ (n : ℕ) := ⌈(n:ℝ)^(1/2+ε)⌉₊
  have hrange : ∀ᶠ n : ℕ in atTop, inRange ε n (k₀ n) := by
    filter_upwards [ceil_power (a := 1/2+ε) (b := 2/3-ε) (by linarith) (by linarith)]
      with n hn
    exact ⟨Nat.le_ceil _,hn⟩
  obtain ⟨P,hP,hl⟩ := main ε he he12
  apply Refutation.no_weak_refutation (fun n => P n (k₀ n)) D k
  · filter_upwards [hk, ceil_power (a := 1/2+ε) (b := 1/2+δ) (by linarith) (by linarith),
      hrange, Regime.palette he] with n h hu hr hp
    intro x hx
    have hle : k₀ n ≤ k n := by exact_mod_cast hu.trans h
    have hpos := (hp (k₀ n) hr).1
    exact (hP _ _ (by omega) x hx).mono hle
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hl D hD η hη,hrange] with n h hr
    exact h (k₀ n) hr

end PlantedColoring.MainTheorem
