import PlantedColoring.PolynomialBridge
import PlantedColoring.Conjecture

/-! Normalize polynomial refutation certificates using their exact expectation
under G(n,1/2). Subtracting the null mean and dividing by one minus the
mean preserves the pointwise certificate and the bound on multilinear degree. -/
noncomputable section
open Filter Finset MvPolynomial
open scoped BigOperators Topology
namespace PlantedColoring.Separation
open Fourier PolynomialBridge
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem av_const (c : ℝ) : uniform (fun _ : Cube E => c) = c := by
  simp [uniform,Cube,Fintype.card_bool, nsmul_eq_mul]

private theorem av_sub (f g : Cube E → ℝ) :
    uniform (fun x => f x-g x) = uniform f-uniform g := by
  simp only [uniform,sum_sub_distrib,sub_div]

private theorem av_add (f g : Cube E → ℝ) :
    uniform (fun x => f x+g x) = uniform f+uniform g := by
  simp only [uniform,sum_add_distrib,add_div]

private theorem second_nonneg (f : Cube E → ℝ) : 0 ≤ uniform (fun x => f x^2) :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem centered_second (f : Cube E → ℝ) :
    uniform (fun x => (f x-uniform f)^2) = uniform (fun x => f x^2)-(uniform f)^2 := by
  let m := uniform f
  have hx (x : Cube E) : (f x-m)^2 = (f x^2-(2*m)*f x)+m^2 := by ring
  change uniform (fun x => (f x-m)^2) = uniform (fun x => f x^2)-m^2
  simp_rw [hx]
  rw [av_add,av_sub,uniform_mul,av_const]
  change _-(2*m)*m+m^2 = _
  ring

/-- The denominator is positive for all sufficiently large n for any strongly
separating sequence. Multilinearizing before the affine change also handles
inputs originally written with high powers of the same edge. -/
def normalize (p : MvPolynomial E ℝ) : MvPolynomial E ℝ :=
  let m := uniform (evaluate p)
  C (1-m)⁻¹ * (multilinearize p - C m)

theorem eval_normalize (p : MvPolynomial E ℝ) (x : Cube E) :
    evaluate (normalize p) x = (evaluate p x-uniform (evaluate p))/(1-uniform (evaluate p)) := by
  simp only [normalize,evaluate,map_mul,map_sub,eval_C]
  change (1-uniform (evaluate p))⁻¹*(evaluate (multilinearize p) x-uniform (evaluate p)) = _
  rw [evaluate_multilinearize,div_eq_mul_inv,mul_comm]
  rfl

private theorem normalized_degree_le (p : MvPolynomial E ℝ) :
    (normalize p).totalDegree ≤ (multilinearize p).totalDegree := by
  unfold normalize
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C,zero_add] using
    totalDegree_sub_C_le (multilinearize p) (uniform (evaluate p))

theorem degree_normalize (p : MvPolynomial E ℝ) :
    (multilinearize (normalize p)).totalDegree ≤ (multilinearize p).totalDegree :=
  (totalDegree_multilinearize _).trans (normalized_degree_le p)

/-- When the null mean is different from one, the displayed polynomial
itself has exactly the degree of the original multilinear representative. -/
theorem exact_totalDegree (p : MvPolynomial E ℝ) (h : uniform (evaluate p) ≠ 1) :
    (normalize p).totalDegree = (multilinearize p).totalDegree := by
  let m := uniform (evaluate p)
  have hn : 1-m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have rev : C (1-m) * normalize p + C m = multilinearize p := by
    unfold normalize
    change C (1-m) * (C (1-m)⁻¹ * (multilinearize p-C m)) + C m = _
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hn,map_one,one_mul,sub_add_cancel]
  apply le_antisymm (normalized_degree_le p)
  calc
    _ = (C (1-m) * normalize p + C m).totalDegree := congrArg totalDegree rev.symm
    _ ≤ _ := totalDegree_add _ _
    _ ≤ (normalize p).totalDegree := by
      simp only [totalDegree_C,Nat.max_zero]
      simpa only [totalDegree_C,zero_add] using totalDegree_mul (C (1-m)) (normalize p)

/-- The transformed second moment is the original null variance divided by the
square of the distance between the null mean and the certificate threshold. -/
theorem second_normalize (p : MvPolynomial E ℝ) :
    uniform (fun x => (evaluate (normalize p) x)^2) =
      (uniform (fun x => (evaluate p x)^2)-(uniform (evaluate p))^2)/(1-uniform (evaluate p))^2 := by
  let f := evaluate p
  let m := uniform f
  have hx (x : Cube E) : (evaluate (normalize p) x)^2 = (1-m)⁻¹^2*(f x-m)^2 := by
    rw [eval_normalize,div_eq_mul_inv,mul_pow,mul_comm]
  simp_rw [hx]
  rw [uniform_mul,centered_second f,inv_pow,←div_eq_inv_mul]

/-- Exact null mean and the finite-sample bound for the renormalized second
moment. Every input on which the original polynomial is at least one still
satisfies that same inequality. -/
theorem normalize_certificate (p : MvPolynomial E ℝ)
    (h : uniform (fun x => (evaluate p x)^2) ≤ 1/4) :
    uniform (evaluate (normalize p)) = 0 ∧
    uniform (fun x => (evaluate (normalize p) x)^2) ≤ 4*uniform (fun x => (evaluate p x)^2) ∧
    ∀ x, 1 ≤ evaluate p x → 1 ≤ evaluate (normalize p) x := by
  let f := evaluate p
  let m := uniform f
  have hv := second_nonneg (fun x => f x-m)
  have hv' := centered_second f
  change 0 ≤ uniform (fun x => (f x-uniform f)^2) at hv
  rw [hv'] at hv
  change uniform (fun x => f x^2) ≤ 1/4 at h
  have hm : m ≤ 1/2 := by
    change 0 ≤ uniform (fun x => f x^2)-m^2 at hv
    nlinarith
  have hpos : 0 < 1-m := by linarith
  have hx (x : Cube E) : evaluate (normalize p) x = (1-m)⁻¹ * (f x-m) := by
    rw [eval_normalize,div_eq_mul_inv,mul_comm]
  constructor
  · rw [funext hx,uniform_mul,av_sub,av_const]
    change (1-m)⁻¹ * (m-m) = 0
    simp
  constructor
  · rw [second_normalize]
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hd : 1 ≤ 4*(1-m)^2 := by nlinarith [sq_nonneg (m-1/2)]
    have hn := mul_le_mul_of_nonneg_left hd (second_nonneg f)
    change uniform (fun x => f x^2)-m^2 ≤ 4*uniform (fun x => f x^2)*(1-m)^2
    nlinarith only [hn,sq_nonneg m]
  · intro x hx1
    rw [eval_normalize]
    exact (le_div_iff₀ hpos).mpr (by change 1*(1-m) ≤ evaluate p x-m; linarith)

/-- A strongly separating sequence yields a centered sequence of the same
degree bound whose null second moment still tends to zero. -/
theorem strong_to_centered {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : (n : ℕ) → MvPolynomial (V n) ℝ)
    (hz : Tendsto (fun n => uniform (fun x => (evaluate (p n) x)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => uniform (fun x => (evaluate (normalize (p n)) x)^2)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (multilinearize (normalize (p n))).totalDegree ≤ (multilinearize (p n)).totalDegree ∧
      uniform (evaluate (normalize (p n))) = 0 ∧
      ∀ x, 1 ≤ evaluate (p n) x → 1 ≤ evaluate (normalize (p n)) x := by
  have hs := hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  constructor
  · apply squeeze_zero' (Eventually.of_forall fun _ => second_nonneg _)
    · filter_upwards [hs] with n hn; exact (normalize_certificate (p n) hn.le).2.1
    · simpa using hz.const_mul 4
  · filter_upwards [hs] with n hn
    have h := normalize_certificate (p n) hn.le
    exact ⟨degree_normalize _,h.1,h.2.2⟩

/-- No sequence of strongly separating edge-indicator polynomials in the full
degree and color range in which weak separation was ruled out. -/
theorem no_strong_refutation {δ : ℝ} (hδ : 0 < δ) (k D : ℕ → ℕ) (hD : DegreeBound.admissible D)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ p : (n : ℕ) → MvPolynomial (GraphLaw.Edge (Fin n)) ℝ,
      (∀ᶠ n in atTop, (multilinearize (p n)).totalDegree ≤ D n ∧
        ∀ x, (GraphLaw.graph x).Colorable (k n) → 1 ≤ evaluate (p n) x) ∧
      Tendsto (fun n => uniform (fun x => (evaluate (p n) x)^2)) atTop (𝓝 0) := by
  rintro ⟨p,hp,hz⟩
  apply PolynomialBridge.no_weak_refutation hδ k D hD hk
  refine ⟨fun n => normalize (p n),1,?_⟩
  obtain ⟨hlim,hcert⟩ := strong_to_centered p hz
  filter_upwards [hp,hcert,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hc hb
  exact ⟨hc.1.trans hn.1,hc.2.1,hb.le,fun x hx => hc.2.2 x (hn.2 x hx)⟩

/-- In particular, the same no-strong conclusion applies at the explicit
superlogarithmic degree in the resolution of the conjecture. -/
theorem no_strong_at_three_halves {δ : ℝ} (hδ : 0 < δ) (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/2+δ) ≤ k n) :
    ¬ ∃ p : (n : ℕ) → MvPolynomial (GraphLaw.Edge (Fin n)) ℝ,
      (∀ᶠ n in atTop, (multilinearize (p n)).totalDegree ≤ Conjecture.degree n ∧
        ∀ x, (GraphLaw.graph x).Colorable (k n) → 1 ≤ evaluate (p n) x) ∧
      Tendsto (fun n => uniform (fun x => (evaluate (p n) x)^2)) atTop (𝓝 0) :=
  no_strong_refutation hδ k _ Conjecture.degree_admissible hk

end PlantedColoring.Separation
