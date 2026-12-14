import OMAStatements.S_mo_476959
import Mathlib

/-!
The `j`-th coordinate of `Xᵀ v` is the residual `∑ i, x (j + i) * v i`. Pairing the eigenvector
equation with `v` and using `v ⬝ v = 1` gives `a = v ⬝ (X Xᵀ v) = (Xᵀ v) ⬝ (Xᵀ v)`, the sum of the
squared residuals. Each term of a sum of squares is at most the sum, and the sum vanishes exactly
when every term does.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a X residual hv hX
  have hvv : dotProduct v v = 1 := by
    rw [← hv]
    exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm
  have h1 : dotProduct v ((X * X.transpose).mulVec v) = a := by
    rw [hX, dotProduct_smul, hvv, smul_eq_mul, mul_one]
  have h2 : dotProduct v ((X * X.transpose).mulVec v) =
      dotProduct (X.transpose.mulVec v) (X.transpose.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have ha : a = ∑ j, residual j ^ 2 := by
    rw [← h1, h2]
    show ∑ j, (X.transpose.mulVec v) j * (X.transpose.mulVec v) j = ∑ j, residual j ^ 2
    exact Finset.sum_congr rfl fun j _ => (sq (residual j)).symm
  have hle : ∀ j, residual j ^ 2 ≤ a := by
    intro j
    rw [ha]
    exact Finset.single_le_sum (f := fun j => residual j ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  refine ⟨ha, hle, ?_, ?_⟩
  · intro h0 j
    have h := hle j
    rw [h0] at h
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
  · intro h
    rw [ha]
    exact Finset.sum_eq_zero fun j _ => by rw [h j]; exact zero_pow two_ne_zero
