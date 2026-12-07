import PlantedColoring.CumulantIndependence

import PlantedColoring.RawExpansion

import Mathlib.Algebra.Polynomial.Div
open scoped BigOperators Classical Polynomial
open Polynomial

namespace PlantedColoring.MomentInversion
open PlantedColoring.DiagramMoments
open PlantedColoring.CumulantIndependence
noncomputable section
variable {J K T : Type*} [Fintype J]

/-- Read a set of local factor indices as a subset of the global index set. -/
def liftSet (b : Finset J) (s : Finset b) : Finset J := s.map ⟨Subtype.val, Subtype.val_injective⟩

def localMoment (M : Finset J → ℝ) (b : Finset J) (s : Finset b) : ℝ := M (liftSet b s)

private def labelsByFiber (g : J → K) : (J → T) ≃ ((k : K) → fiber g k → T) where
  toFun f _ j := f j
  invFun f j := f (g j) ⟨j, by simp [fiber]⟩
  left_inv _ := rfl
  right_inv f := by
    funext k j
    obtain ⟨j,hj⟩ := j
    have ht : g j = k := (Finset.mem_filter.mp hj).2
    subst k
    rfl

private theorem paired_fiber (g : J → K) (f : J → T) (k : K) (t : T) :
    liftSet (fiber g k) (fiber (fun j : fiber g k => f j.val) t) =
       fiber (fun j => (g j, f j)) (k,t) := by
  ext j
  simp [fiber, liftSet]
  constructor
  · rintro ⟨h,h'⟩; exact ⟨h,(Finset.mem_filter.mp h').2⟩
  · rintro ⟨h,h'⟩; exact ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩

private def blockRep (M : Finset J → ℝ) (r : ℝ) (b : Finset J) :=
  (replica (localMoment M b)).eval r

omit [Fintype J] in
private theorem empty_local (M : Finset J → ℝ) (hM : M ∅ = 1) (b : Finset J) :
    localMoment M b ∅ = 1 := by simpa [localMoment,liftSet] using hM

omit [Fintype J] in
private theorem empty_blockRep (M : Finset J → ℝ) (hM : M ∅ = 1) (t : ℕ) :
    blockRep M t ∅ = 1 := by
  unfold blockRep
  rw [replica_eval _ (empty_local M hM _)]
  simp [localMoment,liftSet, fiber, hM]

private theorem sum_inst {A : Type*} (a b : Fintype A) (f : A → ℝ) :
    (@Finset.univ A a).sum f = (@Finset.univ A b).sum f := by rw [Subsingleton.elim a b]

private theorem grouped (M : Finset J → ℝ) (hM : M ∅ = 1) (n t : ℕ) (g : J → Fin n) :
    (∏ k, blockRep M t (fiber g k)) =
      ∑ f : J → Fin t, ∏ p : Fin n × Fin t, M (fiber (fun j => (g j,f j)) p) := by
  simp only [blockRep, replica_eval _ (empty_local M hM _)]
  let e := labelsByFiber (T := Fin t) g
  have he (f : J → Fin t) : (∏ k, ∏ z : Fin t,
      localMoment M (fiber g k) (fiber (e f k) z)) =
      ∏ p : Fin n × Fin t, M (fiber (fun j => (g j,f j)) p) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro k _
    apply Finset.prod_congr rfl
    intro z _
    exact congrArg M (paired_fiber g f k z)
  let F := fun (k : Fin n) (g' : fiber g k → Fin t) => ∏ k', localMoment M (fiber g k) (fiber g' k')
  calc
    _ = ∏ k, ∑ x, F k x := by
      apply Finset.prod_congr rfl
      intro k _
      exact sum_inst _ _ (F k)
    _ = ∑ x : (k : Fin n) → (fiber g k → Fin t), ∏ k, F k (x k) := Fintype.prod_sum F
    _ = ∑ f : J → Fin t, ∏ k, F k (e f k) := (e.sum_comp (fun x => ∏ k, F k (x k))).symm
    _ = _ := Finset.sum_congr rfl (fun f _ => he f)

/-- Assigning nm replicas is the same as first assigning n groups, then m independent
labels within each group. This polynomial identity is also valid at a nonintegral outer variable. -/
theorem replica_iteration (M : Finset J → ℝ) (hM : M ∅ = 1) (t : ℕ) :
    (replica M).comp (C (t : ℝ) * X) = replica (blockRep M t) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨n,rfl⟩
  change ((replica M).comp _).eval (n : ℝ) = _
  rw [eval_comp, eval_mul, eval_C, eval_X, replica_eval _ (empty_blockRep M hM t)]
  have hc : (t : ℝ) * n = Fintype.card (Fin n × Fin t) := by simp [mul_comm]
  rw [hc, replica_eval_type _ hM]
  simp_rw [grouped M hM n t]
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => Fin n) (fun _ => Fin t)
  calc
    _ = ∑ p : (J → Fin n) × (J → Fin t), ∏ k, M (fiber (e.symm p) k) :=
      (e.symm.sum_comp (fun g => ∏ k, M (fiber g k))).symm
    _ = _ := Fintype.sum_prod_type _

private def normalized (M : Finset J → ℝ) (b : Finset J) :=
  (replica (localMoment M b)).divX

omit [Fintype J] in
private theorem block_factor (M : Finset J → ℝ) (b : Finset J) (hb : b.Nonempty) (t : ℝ) :
    blockRep M t b = t * (normalized M b).eval (t : ℝ) := by
  let _ : Nonempty b := hb.to_subtype
  have hzero : (replica (localMoment M b)).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, replica_zero]
  have hh := X_mul_divX_add (replica (localMoment M b))
  rw [hzero, map_zero, add_zero] at hh
  simpa only [blockRep, normalized, eval_mul, eval_X] using congrArg (eval t) hh.symm

omit [Fintype J] in
private theorem normalized_zero (M : Finset J → ℝ) (b : Finset J) (hb : b.Nonempty) :
    (normalized M b).eval 0 = cumulant (localMoment M b) := by
  let _ : Nonempty b := hb.to_subtype
  rw [← coeff_zero_eq_eval_zero, normalized, coeff_divX, zero_add, replica_linear]

private theorem scaled_falling (k : ℕ) (x : ℝ) (hx : x ≠ 0) :
    (descPochhammer ℝ k).eval x⁻¹ * x^k = ∏ i ∈ Finset.range k, (1 - (i : ℝ)*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, pow_succ,
      Finset.prod_range_succ, ← ih]
    field_simp

private def inversionPolynomial (M : Finset J → ℝ) : ℝ[X] :=
  ∑ π : Partition J, (∏ i ∈ Finset.range π.parts.card, (1 - C (i : ℝ) * X)) *
    ∏ b ∈ π.parts, normalized M b

private theorem replica_at_one (M : Finset J → ℝ) (hM : M ∅ = 1) :
    (replica M).eval 1 = M Finset.univ := by
  have h := replica_eval M hM 1
  simpa [fiber] using h

private theorem eval_inversion (M : Finset J → ℝ) (hM : M ∅ = 1) (t : ℕ) (ht : 0 < t) :
    (inversionPolynomial M).eval (t : ℝ) = M Finset.univ := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := congrArg (eval (t : ℝ)⁻¹) (replica_iteration M hM t)
  simp only [eval_comp, eval_mul, eval_C, eval_X, mul_inv_cancel₀ ht', replica_at_one M hM] at h
  rw [h]
  simp only [replica, inversionPolynomial, eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro π _
  have hp : (∏ b ∈ π.parts, blockRep M t b) =
      (t : ℝ)^π.parts.card * ∏ b ∈ π.parts, (normalized M b).eval (t : ℝ) := by
    calc
      _ = ∏ b ∈ π.parts, ((t : ℝ) * (normalized M b).eval (t : ℝ)) :=
        Finset.prod_congr rfl (fun b hb => block_factor M b (π.nonempty_of_mem_parts hb) t)
      _ = _ := by simp [Finset.prod_mul_distrib]
  rw [hp, ← mul_assoc, scaled_falling _ _ ht']
  simp [eval_prod]

/-- Moment–cumulant inversion for the same partition cumulant used in the diagram estimates. -/
theorem moment_cumulant_inversion (M : Finset J → ℝ) (hM : M ∅ = 1) :
    M Finset.univ = ∑ π : Partition J, ∏ b ∈ π.parts, cumulant (localMoment M b) := by
  have hi : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℝ)) :=
    (Nat.cast_injective (R := ℝ)).comp Nat.succ_injective
  have hpoly : inversionPolynomial M = C (M Finset.univ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_C] using eval_inversion M hM (n+1) (Nat.succ_pos _)
  have hh := congrArg (eval 0) hpoly.symm
  simp only [eval_C, inversionPolynomial, eval_finsetSum, eval_mul, eval_prod, eval_sub,
    eval_one,eval_X,mul_zero,sub_zero,Finset.prod_const_one,one_mul] at hh
  refine hh.trans (Finset.sum_congr rfl ?_)
  intro π _
  exact Finset.prod_congr rfl (fun b hb => normalized_zero M b (π.nonempty_of_mem_parts hb))

/-- The finite-sample product moment is the sum over products of actual joint cumulants,
with every block evaluated on the original random variables. -/
theorem joint_moment_inversion {A : Type*} [Fintype A] [Nonempty A] (Y : J → A → ℝ) :
    avg (fun x => ∏ j, Y j x) =
      ∑ π : Partition J, ∏ b ∈ π.parts, RawExpansion.joint (fun j : b => Y j.val) := by
  let M := fun b : Finset J => avg (fun x => ∏ j ∈ b, Y j x)
  have hM : M ∅ = 1 := by simp [M,avg_one]
  refine (moment_cumulant_inversion M hM).trans (Finset.sum_congr rfl ?_)
  intro π _
  apply Finset.prod_congr rfl
  intro b _
  unfold RawExpansion.joint
  apply congrArg cumulant
  funext s
  simp [localMoment, liftSet, M, Finset.prod_map]

end
end PlantedColoring.MomentInversion
