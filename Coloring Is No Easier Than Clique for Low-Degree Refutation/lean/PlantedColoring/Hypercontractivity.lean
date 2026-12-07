import PlantedColoring.RootedCopies

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-! The finite Boolean hypercontractive estimate at every even moment order. -/
noncomputable section
open scoped BigOperators
namespace PlantedColoring.Hypercontractivity
open PlantedColoring.Fourier

private theorem choose_even (p j : ℕ) :
    (2*p).choose (2*j) ≤ p.choose j * (2*p)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let k := 2*j
    have h1 := Nat.choose_succ_right_eq (2*p) k
    have h2 := Nat.choose_succ_right_eq (2*p) (k+1)
    have h3 := Nat.choose_succ_right_eq p j
    have hd : 2*p-k = 2*(p-j) := by dsimp [k]; omega
    have hle : 2*p-(k+1) ≤ 2*p := Nat.sub_le _ _
    have hsingle : 1 ≤ k+1 := by omega
    have h : (2*p).choose (k+2) * ((k+2)*(k+1)) ≤
        (p.choose (j+1) * (2*p)^(j+1)) * ((k+2)*(k+1)) := by
      calc
        _ = ((2*p).choose (k+1)*(k+1)) * (2*p-(k+1)) := by
          rw [← Nat.mul_assoc, h2]; ring
        _ = ((2*p).choose k * (2*(p-j))) * (2*p-(k+1)) := by rw [h1,hd]
        _ ≤ (p.choose j * (2*p)^j * (2*(p-j))) * (2*p) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) hle
        _ = (p.choose j * (p-j)) * ((2*p)^(j+1)*2) := by ring
        _ = (p.choose (j+1) * (2*p)^(j+1)) * (k+2) := by rw [← h3]; dsimp [k]; ring
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h' := Nat.le_of_mul_le_mul_right h (show 0 < (k+2)*(k+1) by positivity)
    simpa [k, Nat.mul_succ] using h'

private theorem paired_sum (f : ℕ → ℝ) (p : ℕ) :
    ∑ i ∈ Finset.range (2*p+1), (f i + (-1:ℝ)^i * f i) =
      2*∑ j ∈ Finset.range (p+1), f (2*j) := by
  induction p with
  | zero => simp [two_mul]
  | succ p ih =>
    rw [show 2*(p+1)+1 = (2*p+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun j => f (2*j)) (p+1)]
    have he : (-1:ℝ)^(2*p) = 1 := (even_two_mul p).neg_one_pow
    rw [show 2*(p+1) = 2*p+1+1 by omega]
    simp only [pow_succ,he]
    ring

/-- The two-point inequality, with the 2p coefficient sufficient for the
standard graph-cube bound. -/
theorem two_point (a b : ℝ) (p : ℕ) :
    ((a+b)^(2*p) + (a-b)^(2*p))/2 ≤ (a^2+(2*(p:ℝ))*b^2)^p := by
  let f := fun i : ℕ => b^i * a^(2*p-i) * ((2*p).choose i:ℝ)
  have plus : (a+b)^(2*p) = ∑ i ∈ Finset.range (2*p+1), f i := by rw [add_comm,add_pow]
  have minus : (a-b)^(2*p) = ∑ i ∈ Finset.range (2*p+1), (-1:ℝ)^i * f i := by
    rw [show a-b = (-1)*b+a by ring,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]; rw [mul_pow]; ring
  rw [plus,minus,← Finset.sum_add_distrib,paired_sum]
  rw [show a^2+(2*(p:ℝ))*b^2 = (2*(p:ℝ))*b^2+a^2 by ring,add_pow]
  calc
    _ = ∑ j ∈ Finset.range (p+1), f (2*j) := by ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hc : (((2*p).choose (2*j) : ℕ):ℝ) ≤ (p.choose j:ℝ)*(2*(p:ℝ))^j := by
        exact_mod_cast choose_even p j
      dsimp [f]
      rw [show 2*p-2*j=2*(p-j) by omega, pow_mul,pow_mul, mul_pow]
      calc
        _ ≤ ((b^2)^j*(a^2)^(p-j))*((p.choose j:ℝ)*(2*(p:ℝ))^j) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring

/-- A homogeneous version of finite Minkowski, with an arbitrary common
normalizing factor. -/
private theorem add_moment {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (p : ℕ) (hp : 1 ≤ p) {N A B : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (h1 : ∑ i ∈ s, (f i)^p ≤ N*A^p) (h2 : ∑ i ∈ s, (g i)^p ≤ N*B^p) :
    ∑ i ∈ s, (f i+g i)^p ≤ N*(A+B)^p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpne : p ≠ 0 := by omega
  have h := Real.Lp_add_le_of_nonneg s hp' hf hg
  simp only [Real.rpow_natCast,one_div] at h
  have hNroot (X : ℝ) (hX : 0 ≤ X) :
      (N*X^p)^((p:ℝ)⁻¹) = N^((p:ℝ)⁻¹)*X := by
    rw [Real.mul_rpow hN (pow_nonneg hX _),Real.pow_rpow_inv_natCast hX hpne]
  have r1 := Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi => pow_nonneg (hf i hi) _)) h1 (inv_nonneg.mpr hp0.le)
  have r2 := Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi => pow_nonneg (hg i hi) _)) h2 (inv_nonneg.mpr hp0.le)
  rw [hNroot _ hA] at r1
  rw [hNroot _ hB] at r2
  apply (Real.rpow_le_rpow_iff (Finset.sum_nonneg (fun i hi =>
    pow_nonneg (add_nonneg (hf i hi) (hg i hi)) _)) (mul_nonneg hN (pow_nonneg (add_nonneg hA hB) _))
      (inv_pos.mpr hp0)).mp
  rw [hNroot _ (add_nonneg hA hB),mul_add]
  exact h.trans (add_le_add r1 r2)


variable {E : Type*} [DecidableEq E]

private theorem split_subsets (U : Finset E) (e : E) (he : e ∉ U) (f : Finset E → ℝ) :
    ∑ S ∈ (insert e U).powerset, f S =
      (∑ S ∈ U.powerset, f S) + ∑ S ∈ U.powerset, f (insert e S) := by
  classical
  have hno (S : Finset E) (hS : S ∈ U.powerset) : e ∉ S :=
    fun h => he ((Finset.mem_powerset.mp hS) h)
  rw [Finset.powerset_insert,Finset.sum_union,Finset.sum_image]
  · intro S hS T hT h
    have h' := congrArg (Finset.erase · e) h
    simpa [Finset.erase_insert (hno S hS),Finset.erase_insert (hno T hT)] using h'
  · rw [Finset.disjoint_left]
    intro S hS hT
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hT
    exact hno _ hS (Finset.mem_insert_self ..)

private def basis (S T : Finset E) : ℝ := ∏ i ∈ S, if i ∈ T then (-1:ℝ) else 1

private def poly (U : Finset E) (c : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ S ∈ U.powerset, c S * basis S T

private def energy (U : Finset E) (c : Finset E → ℝ) (K : ℝ) : ℝ :=
  ∑ S ∈ U.powerset, K^S.card * (c S)^2

omit [DecidableEq E] in
private theorem energy_nonnegative (U : Finset E) (c : Finset E → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ energy U c K := Finset.sum_nonneg fun _ _ => by positivity

private lemma poly_split (U : Finset E) {e : E} (he : e ∉ U) (c : Finset E → ℝ)
    (T : Finset E) (hT : T ∈ U.powerset) :
    poly (insert e U) c T = poly U c T + poly U (fun S => c (insert e S)) T ∧
    poly (insert e U) c (insert e T) = poly U c T - poly U (fun S => c (insert e S)) T := by
  classical
  have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
  have heS : ∀ S ∈ U.powerset, e ∉ S :=
    fun S hS h => he (Finset.mem_powerset.mp hS h)
  have stable (S : Finset E) (hS : S ∈ U.powerset) : basis S (insert e T) = basis S T := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ e := fun h => heS S hS (h ▸ hj)
    simp [Finset.mem_insert,hne]
  unfold poly
  rw [split_subsets U e he,split_subsets U e he]
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro S hS
    simp [basis,Finset.prod_insert (heS S hS),heT]
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun S hS => by rw [stable S hS]
    · apply Finset.sum_congr rfl
      intro S hS
      have h : basis (insert e S) (insert e T) = -basis S T := by
        rw [← stable S hS]
        simp [basis,Finset.prod_insert (heS S hS)]
      rw [h]; ring

private theorem energy_split (U : Finset E) {e : E} (he : e ∉ U) (c : Finset E → ℝ) (K : ℝ) :
    energy (insert e U) c K = energy U c K + K*energy U (fun S => c (insert e S)) K := by
  unfold energy
  rw [split_subsets U e he,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hnot : e ∉ S := fun h => he (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hnot,pow_succ]
  ring

/-- The full weighted Walsh inequality obtained by adding one independent
coordinate at a time. Both the cube and the character index set are written
here as the powerset of the active coordinates. -/
private theorem subset_hyper (U : Finset E) (p : ℕ) (hp : 1 ≤ p) (c : Finset E → ℝ) :
    ∑ T ∈ U.powerset, (poly U c T)^(2*p) ≤
      (2:ℝ)^U.card * (energy U c (2*(p:ℝ)))^p := by
  classical
  induction U using Finset.induction_on generalizing c with
  | empty =>
    simp [poly,basis,energy,pow_mul]
  | @insert e U he ih =>
    let K := 2*(p:ℝ)
    let A := energy U c K
    let c' := fun S => c (insert e S)
    let B := energy U c' K
    let f := poly U c
    let g := poly U c'
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hA : 0 ≤ A := energy_nonnegative U c hK
    have hB : 0 ≤ B := energy_nonnegative U c' hK
    have h₁ : ∑ T ∈ U.powerset, ((f T)^2)^p ≤ (2:ℝ)^U.card * A^p := by
      simpa [f,A,K,pow_mul] using ih c
    have h₂ : ∑ T ∈ U.powerset, (K*(g T)^2)^p ≤ (2:ℝ)^U.card * (K*B)^p := by
      simp_rw [mul_pow,← Finset.mul_sum]
      calc
        _ ≤ K^p * ((2:ℝ)^U.card * B^p) :=
          mul_le_mul_of_nonneg_left (by simpa [g,B,K,pow_mul] using ih c') (by positivity)
        _ = _ := by ring
    have hm := add_moment U.powerset (fun T => (f T)^2) (fun T => K*(g T)^2) p hp
      (show (0:ℝ) ≤ 2^U.card by positivity) hA (mul_nonneg hK hB)
      (fun _ _ => sq_nonneg _) (fun _ _ => mul_nonneg hK (sq_nonneg _)) h₁ h₂
    rw [split_subsets U e he, ← Finset.sum_add_distrib,energy_split U he, Finset.card_insert_of_notMem he,pow_succ]
    calc
      _ ≤ ∑ T ∈ U.powerset, 2*((f T)^2+K*(g T)^2)^p := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨hplus,hminus⟩ := poly_split U he c T hT
        rw [hplus,hminus]
        exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp (two_point (f T) (g T) p)
      _ = 2 * ∑ T ∈ U.powerset, ((f T)^2+K*(g T)^2)^p := (Finset.mul_sum ..).symm
      _ ≤ 2 * ((2:ℝ)^U.card * (A+K*B)^p) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by change _ = 2^U.card*2*(A+K*B)^p; ring


variable [Fintype E]

private def configEquiv : Finset E ≃ Cube E where
  toFun T := fun e => decide (e ∈ T)
  invFun x := Finset.univ.filter (fun e => x e = true)
  left_inv T := by ext e; simp
  right_inv x := by funext e; cases h : x e <;> simp [h]

private theorem character_config (T S : Finset E) : character S (configEquiv T) = basis S T := by
  rw [character,Finset.prod_ite_mem_eq]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ T <;> simp [configEquiv, he, sign]

/-- All even moments of an arbitrary multilinear Walsh expansion on a finite
Boolean cube. The only hypotheses are the degree bound and p≥1. -/
theorem uniform_even_moment (I : Finset (Finset E)) (c : Finset E → ℝ) (ell p : ℕ)
    (hdeg : ∀ S ∈ I, S.card ≤ ell) (hp : 1 ≤ p) :
    uniform (fun x => (expansion I c x)^(2*p)) ≤
      ((2*(p:ℝ))^ell * uniform (fun x => (expansion I c x)^2))^p := by
  classical
  let K := 2*(p:ℝ)
  let c' := fun S => if S ∈ I then c S else 0
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast (show 1 ≤ 2*p by omega)
  have hpoly (T : Finset E) : poly Finset.univ c' T = expansion I c (configEquiv T) := by
    unfold poly expansion
    simp_rw [character_config]
    simp [c',ite_mul]
  have henergy : energy Finset.univ c' K ≤ K^ell * ∑ S ∈ I, (c S)^2 := by
    unfold energy
    simp only [Finset.powerset_univ, c',ite_pow,zero_pow (by decide : 2 ≠ 0),mul_ite,mul_zero,
      Finset.sum_ite_mem,Finset.univ_inter,Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (hdeg S hS)) (sq_nonneg _)
  rw [expansion_norm, uniform, div_le_iff₀ (by positivity)]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset E).powerset, (poly Finset.univ c' T)^(2*p) := by
      simp only [Finset.powerset_univ]
      symm
      exact Fintype.sum_equiv configEquiv _ _ fun T => congrArg (·^(2*p)) (hpoly T)
    _ ≤ _ := subset_hyper Finset.univ p hp c'
    _ ≤ _ := by
      rw [Finset.card_univ,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (energy_nonnegative _ _ (zero_le_one.trans hK1)) henergy _) (by positivity)

/-- Summing finitely many bounded-degree polynomials preserves the same
hypercontractive moment estimate even if their input coordinates overlap. -/
theorem mixture_even_moment {H : Type*} (shapes : Finset H) (I : H → Finset (Finset E))
    (c : H → Finset E → ℝ) (ell p : ℕ) (hdeg : ∀ h ∈ shapes, ∀ S ∈ I h, S.card ≤ ell)
    (hp : 1 ≤ p) :
    uniform (fun x => (∑ h ∈ shapes, expansion (I h) (c h) x)^(2*p)) ≤
      ((2*(p:ℝ))^ell * uniform (fun x => (∑ h ∈ shapes, expansion (I h) (c h) x)^2))^p := by
  classical
  let J := shapes.biUnion I
  let d := fun S => ∑ h ∈ shapes, if S ∈ I h then c h S else 0
  have hrep (x : Cube E) : expansion J d x = ∑ h ∈ shapes, expansion (I h) (c h) x := by
    unfold expansion
    dsimp [d]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    have hsub : I h ⊆ J := Finset.subset_biUnion_of_mem I hh
    simp [ite_mul,Finset.inter_eq_right.mpr hsub]
  have hj : ∀ S ∈ J, S.card ≤ ell := by
    intro S hS
    obtain ⟨h,hh,hs⟩ := Finset.mem_biUnion.mp hS
    exact hdeg h hh S hs
  simpa only [hrep] using uniform_even_moment J d ell p hj hp

/-- The version with arbitrary scalar weights, in particular the beta
coefficients on compact parameter boxes. -/
theorem weighted_mixture_even_moment {H : Type*} (shapes : Finset H) (I : H → Finset (Finset E))
    (c : H → Finset E → ℝ) (β : H → ℝ) (ell p : ℕ)
    (hdeg : ∀ h ∈ shapes, ∀ S ∈ I h, S.card ≤ ell) (hp : 1 ≤ p) :
    uniform (fun x => (∑ h ∈ shapes, β h * expansion (I h) (c h) x)^(2*p)) ≤
      ((2*(p:ℝ))^ell * uniform (fun x => (∑ h ∈ shapes, β h * expansion (I h) (c h) x)^2))^p := by
  have h (i : H) (x : Cube E) : expansion (I i) (fun T => β i * c i T) x =
      β i * expansion (I i) (c i) x := by
    unfold expansion
    simp [Finset.mul_sum,mul_assoc]
  simpa only [h] using mixture_even_moment shapes I (fun i T => β i * c i T) ell p hdeg hp


open PlantedColoring GraphLaw MomentMap RootedCopies
open Filter

/-- The actual pilot correction at an edge, using all graph-isomorphic copies
in the complete host graph, rather than an abstract polynomial interface. -/
def correction {r n : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (q : ℕ) (β : Fin r → ℝ)
    (e : Edge (Fin n)) (z : Cube (Edge (Fin n))) : ℝ :=
  ∑ i, β i * GraphLaw.insertion q order (families order pattern n) i e z

private theorem actual_support_degree {n v : ℕ} (pat : Finset (Edge (Fin v)))
    (e : Edge (Fin n)) (S : Finset (Edge (Fin n))) (h : S ∈ RootedCopies.supports pat e) :
    S.card ≤ pat.card := by
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨f,rfl⟩ := (mem_copies pat F).mp (Finset.mem_filter.mp hF).1
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le

/-- The exact hypercontractive hypothesis in the clipping estimate follows
for the finite pilot polynomial in the graph law. -/
theorem correction_even_moment {n r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (hv : ∀ i, 2 ≤ order i)
    (ell p : ℕ) (hdeg : ∀ i, (pattern i).card ≤ ell) (hp : 1 ≤ p)
    (q : ℕ) (β : Fin r → ℝ) (e : Edge (Fin n)) :
    uniform (fun z => (correction order pattern q β e z)^(2*p)) ≤
      ((2*(p:ℝ))^ell * uniform (fun z => (correction order pattern q β e z)^2))^p := by
  unfold correction
  simp_rw [RootedCopies.actual_insertion order pattern _ (hv _)]
  apply weighted_mixture_even_moment _ _ _ _ _ _ _ hp
  intro i _ S hS
  exact (actual_support_degree _ _ _ hS).trans (hdeg i)

/-- An explicit common variance constant for every parameter in a given box. -/
private def varianceConstant {r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (B : ℝ) : ℝ :=
  1 + r * ∑ i, B^2 * (2*((pattern i).card : ℝ))

private theorem correction_second_moment {n r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (hv : ∀ i, 2 ≤ order i)
    (q : ℕ) (β : Fin r → ℝ) {B : ℝ} (hβ : ∀ i, |β i| ≤ B)
    (e : Edge (Fin n)) (hn : 0 < n) (hq : n ≤ q^2) :
    uniform (fun z => (correction order pattern q β e z)^2) ≤ varianceConstant order pattern B / n := by
  unfold correction
  let K := fun i : Fin r => 2*((pattern i).card : ℝ)
  have h := Clipping.mixture_square_bound (Finset.univ : Finset (Fin r)) β K
    (fun i z => GraphLaw.insertion q order (families order pattern n) i e z)
    (by exact_mod_cast hn : 0 < (n:ℝ))
    (fun i _ => RootedCopies.actual_insertion_square order pattern i (hv i) q e hn hq)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsum : (∑ i, (β i)^2*K i) ≤ ∑ i, B^2*K i := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hβ i) 2)
      (by dsimp [K]; positivity)
  exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (r:ℝ) by positivity)).trans
    (by unfold varianceConstant; dsimp [K]; linarith)

private abbrev Sample (n q : ℕ) := (Fin n → Fin q) × Cube (Edge (Fin n))

private def sampleWeight (n q : ℕ) (_ : Sample n q) : ℝ := (Fintype.card (Sample n q):ℝ)⁻¹

private theorem sample_pilot {n q : ℕ} (hq : 0 < q) (f : Cube (Edge (Fin n)) → ℝ) :
    (∑ x : Sample n q, sampleWeight n q x * f x.2) = uniform f := by
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht : (∑ _t : Fin n → Fin q, (Fintype.card (Fin n → Fin q):ℝ)⁻¹) = 1 := by
    simp [hqr]
  have hh := Clipping.lift_pilot_mean (fun _ : Fin n → Fin q => (Fintype.card (Fin n → Fin q):ℝ)⁻¹) ht f
  simpa [sampleWeight,Fintype.card_prod,Fintype.card_fun, Fintype.card_bool,div_eq_mul_inv,
    mul_comm] using hh

private theorem actual_raw_bounded {n r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (hv : ∀ i, 2 ≤ order i)
    (q : ℕ) (β : Fin r → ℝ) {B : ℝ} (hβ : ∀ i, |β i| ≤ B)
    (v : ℕ) (horder : ∀ i, order i - 2 ≤ v)
    (hn : 1 ≤ n) (hq : 1 ≤ q) (hsize : 1 + (∑ i, B*(2*((pattern i).card:ℝ))) ≤ n)
    (x : Sample n q) (e : Edge (Fin n)) :
    |raw x.1 x.2 order (families order pattern n) β e| ≤ (n:ℝ)^(v+1) := by
  classical
  let K := fun i : Fin r => 2*((pattern i).card:ℝ)
  refine Clipping.deterministic_edge_bound (q := (q:ℝ)) Finset.univ (fun i => order i - 2)
    (fun i => RootedCopies.supports (pattern i) e) β K (by exact_mod_cast hq) v
    (fun i _ => horder i) (by exact_mod_cast hn) ?_ (fun i _ => by dsimp [K]; positivity) ?_ x.2 ?_
  · intro i _
    dsimp [K,RootedCopies.supports]
    norm_cast
    exact Finset.card_image_le.trans (RootedCopies.rooted_card (pattern i) e)
  · refine (add_le_add_right (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hβ i) (by dsimp [K]; positivity : 0 ≤ K i)) 1).trans ?_
    exact hsize
  · unfold raw
    split_ifs
    · exact Or.inl rfl
    · right
      refine ⟨sign (x.2 e), ?_,?_⟩
      · cases x.2 e <;> norm_num [sign]
      · simp_rw [RootedCopies.actual_insertion order pattern _ (hv _)]
        ring


/-- The unclipped raw graph moment for exactly the same uniform samples as
MomentMap.clippedMoment. -/
def rawMoment {n r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (q : ℕ)
    (F : Finset (Edge (Fin n))) (β : Fin r → ℝ) : ℝ :=
  (∑ x : Sample n q, ∏ e ∈ F, raw x.1 x.2 order (families order pattern n) β e) /
    (Fintype.card (Sample n q) : ℝ)

/-- Every admissible sequence of actual graph inputs has the claimed
superpolynomial clipping bound. No independent tail, variance, amplitude
or hypercontractive hypotheses are required. -/
theorem actual_clipping {r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (hv : ∀ i, 2 ≤ order i)
    (ell : ℕ) (hell : 1 ≤ ell) (hdeg : ∀ i, (pattern i).card ≤ ell)
    (q : ℕ → ℕ) (β : ℕ → Fin r → ℝ) (F : (n : ℕ) → Finset (Edge (Fin n)))
    {B : ℝ} (hbox : ∀ᶠ n in atTop, ∀ i, |β n i| ≤ B)
    (hq : ∀ᶠ n in atTop, n ≤ (q n)^2)
    (hD : ∀ᶠ n in atTop, ((F n).card:ℝ) ≤ (Real.log n)^2) :
    ∀ᶠ n in atTop,
      |rawMoment order pattern (q n) (F n) (β n) -
        clippedMoment order pattern (q := q n) (F n) (β n)| ≤
      Real.exp (-(n:ℝ)^((2*(ell:ℝ))⁻¹)) := by
  classical
  let v := Finset.univ.sup fun i => order i-2
  have hv' (i : Fin r) : order i-2 ≤ v := Finset.le_sup (f := fun i => order i-2) (Finset.mem_univ i)
  let w := fun n => sampleWeight n (q n)
  let u := fun n (e : Edge (Fin n)) (x : Sample n (q n)) =>
    raw x.1 x.2 order (families order pattern n) (β n) e
  let S := fun n (e : Edge (Fin n)) (x : Sample n (q n)) => correction order pattern (q n) (β n) e x.2
  let K := varianceConstant order pattern B
  have hK : 0 < K := by dsimp [K,varianceConstant]; positivity
  have hqpos : ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ q n := by
    filter_upwards [hq,eventually_ge_atTop 1] with n hn hn1
    refine ⟨hn1,?_⟩
    by_contra! hh
    have : q n = 0 := by omega
    simp [this] at hn
    omega
  have hnSize := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (1+∑ i, B*(2*((pattern i).card:ℝ)))
  have hint := Clipping.clipping_error_eventually w F u S ell hell
    (C := ((v+1:ℕ):ℝ)) (K := K) (by positivity) hK
    (fun n x => by dsimp [w,sampleWeight]; positivity) hD
  have hfull : ∀ᶠ n in atTop,
      |(∑ x, w n x * ∏ e ∈ F n, u n e x) -
        (∑ x, w n x * ∏ e ∈ F n, Clipping.clip (u n e x))| ≤
        Real.exp (-(n:ℝ)^((2*(ell:ℝ))⁻¹)) := by
    apply hint
    · filter_upwards [hbox,hqpos,hnSize] with n hb hpos hsize
      intro e _ x
      have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [Real.exp_nat_mul, Real.exp_log hn]
      exact actual_raw_bounded order pattern hv (q n) (β n) hb v hv' hpos.1 hpos.2 hsize x e
    · apply Eventually.of_forall
      intro n e _ x
      dsimp only [u, S]
      unfold raw correction
      split_ifs
      · exact Or.inl rfl
      · right
        refine ⟨sign (x.2 e),by ring,?_⟩
        cases x.2 e <;> norm_num [sign]
    · filter_upwards [hbox,hqpos,hq] with n hb hpos hq'
      intro e _
      change (∑ x : Sample n (q n), sampleWeight n (q n) x *
        (correction order pattern (q n) (β n) e x.2)^2) ≤ K / n
      rw [sample_pilot (show 0 < q n by omega) (fun z => (correction order pattern (q n) (β n) e z)^2)]
      exact correction_second_moment order pattern hv (q n) (β n) hb e (by omega) hq'
    · filter_upwards [hqpos] with n hpos
      intro e _ p hp
      dsimp only [w,S]
      rw [sample_pilot (show 0 < q n by omega) (fun z => (correction order pattern (q n) (β n) e z)^(2*p)),
        sample_pilot (show 0 < q n by omega) (fun z => (correction order pattern (q n) (β n) e z)^2)]
      exact correction_even_moment order pattern hv ell p hdeg hp (q n) (β n) e
  filter_upwards [hfull] with n hn
  simpa only [rawMoment,clippedMoment,w,u,sampleWeight,← Finset.mul_sum,div_eq_inv_mul,GraphLaw.clip,
    Clipping.clip] using hn


private theorem uniform_of_sequences {I : ℕ → Type*} (inh : ∀ n, Nonempty (I n))
    (P : (n : ℕ) → I n → Prop) (h : ∀ f : (n : ℕ) → I n, ∀ᶠ n in atTop, P n (f n)) :
    ∀ᶠ n in atTop, ∀ i, P n i := by
  classical
  let f := fun n => if h : ∃ i, ¬P n i then Classical.choose h else Classical.choice (inh n)
  filter_upwards [h f] with n hf
  by_contra! hn
  exact Classical.choose_spec hn (by simpa [f,hn] using hf)

/-- With the compact box and finite graph templates fixed, one threshold in
n works for all q, graph patterns F and beta in the box. This is the clipping
lemma with exactly the uniform quantifiers used in calibration. -/
theorem actual_clipping_uniform {r : ℕ} (order : Fin r → ℕ)
    (pattern : (i : Fin r) → Finset (Edge (Fin (order i)))) (hv : ∀ i, 2 ≤ order i)
    (ell : ℕ) (hell : 1 ≤ ell) (hdeg : ∀ i, (pattern i).card ≤ ell)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ≤ q^2 → ∀ β : Fin r → ℝ, (∀ i, |β i| ≤ B) →
      ∀ F : Finset (Edge (Fin n)), (F.card:ℝ) ≤ (Real.log n)^2 →
        |rawMoment order pattern q F β - clippedMoment order pattern (q := q) F β| ≤
        Real.exp (-(n:ℝ)^((2*(ell:ℝ))⁻¹)) := by
  classical
  let I := fun n : ℕ => {x : ℕ × (Fin r → ℝ) × Finset (Edge (Fin n)) //
    n ≤ x.1^2 ∧ (∀ i, |x.2.1 i| ≤ B) ∧ (x.2.2.card:ℝ) ≤ (Real.log n)^2}
  have inh (n : ℕ) : Nonempty (I n) := by
    refine ⟨⟨(n+1, fun _ => 0, ∅),?_,?_,?_⟩⟩
    · change n ≤ (n+1)^2
      nlinarith
    · simpa using fun _ : Fin r => hB
    · simpa using sq_nonneg (Real.log (n:ℝ))
  let P := fun n (a : I n) => |rawMoment order pattern a.val.1 a.val.2.2 a.val.2.1 -
    clippedMoment order pattern (q := a.val.1) a.val.2.2 a.val.2.1| ≤
    Real.exp (-(n:ℝ)^((2*(ell:ℝ))⁻¹))
  have hall : ∀ f : (n : ℕ) → I n, ∀ᶠ n in atTop, P n (f n) := by
    intro f
    exact actual_clipping order pattern hv ell hell hdeg
      (fun n => (f n).val.1) (fun n => (f n).val.2.1) (fun n => (f n).val.2.2)
      (B := B) (Eventually.of_forall fun n => (f n).property.2.1)
      (Eventually.of_forall fun n => (f n).property.1) (Eventually.of_forall fun n => (f n).property.2.2)
  filter_upwards [uniform_of_sequences inh P hall] with n h
  intro q hq β hb F hF
  exact h ⟨(q,β,F),hq,hb,hF⟩

end PlantedColoring.Hypercontractivity
