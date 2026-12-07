import CliqueSearch.AmplificationBlend
import CliqueSearch.AmplificationEmbedding

/-! Coordinates of the convex combination on its first active block. -/
noncomputable section
namespace CliqueSearch

def amplificationOutput {B n : ℕ} (w : Fin B → ℝ) (x : Fin B → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (B*n)) :=
  blendBlocks (List.ofFn (fun j => (w j, embedAmplificationBlock j (x j)))) 0

private theorem blend_zero_coordinate {N d : ℕ} (w : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin d) (h : ∀ i, x i v = 0) :
    blendBlocks (List.ofFn fun j => (w j,x j)) 0 v = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change w 0 * x 0 v + (1-w 0) *
      (blendBlocks (List.ofFn fun j : Fin n => (w j.succ,x j.succ)) 0 v) = 0
    rw [h, ih (fun j => w j.succ) (fun j => x j.succ) (fun i => h i.succ)]
    ring

private theorem first_coordinate {N d : ℕ} (w : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin d) (b : Fin N)
    (hz : ∀ i, i ≠ b → x i v = 0) (hw : ∀ j < b, w j = 0) :
    blendBlocks (List.ofFn fun j => (w j,x j)) 0 v = w b * x b v := by
  induction N with
  | zero => exact b.elim0
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) b hz hw
    · intro h _
      change w 0 * x 0 v + (1-w 0) *
        (blendBlocks (List.ofFn fun j : Fin n => (w j.succ,x j.succ)) 0 v) = w 0 * x 0 v
      rw [blend_zero_coordinate _ _ _ (fun j => h j.succ (Fin.succ_ne_zero j))]
      ring
    · intro h1 h2
      change w 0 * x 0 v + (1-w 0) *
        (blendBlocks (List.ofFn fun j : Fin n => (w j.succ,x j.succ)) 0 v) = _
      rw [h2 0 (show 0 < j.val+1 from Nat.zero_lt_succ _)]
      simp only [zero_mul,sub_zero,one_mul,zero_add]
      exact ih (fun l => w l.succ) (fun l => x l.succ) j
        (fun l hl => h1 _ (Fin.succ_injective _ |>.ne hl))
        (fun l hl => h2 _ (Fin.succ_lt_succ_iff.mpr hl))

theorem amplificationOutput_first_coordinate {B n : ℕ} (w : Fin B → ℝ)
    (x : Fin B → EuclideanSpace ℝ (Fin n)) (b : Fin B) (v : Fin n)
    (hz : ∀ j < b, w j = 0) :
    amplificationOutput w x (finProdFinEquiv (b,v)) = w b * x b v := by
  have h := first_coordinate w (fun j => embedAmplificationBlock j (x j))
    (finProdFinEquiv (b,v)) b (fun j hj => by simp [Ne.symm hj]) hz
  simpa [amplificationOutput] using h

end CliqueSearch
