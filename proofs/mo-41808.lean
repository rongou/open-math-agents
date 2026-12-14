import OMAStatements.S_mo_41808
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM h U D X S
  have hd : D * D = diagonal h.eigenvalues := by
    rw [show D = diagonal (Real.sqrt ∘ h.eigenvalues) from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
  have hs : (U : Matrix (Fin n) (Fin n) ℝ) * diagonal h.eigenvalues * (star U : Matrix (Fin n) (Fin n) ℝ) = M := by
    simpa [U] using h.spectral_theorem.symm
  have ht : Dᵀ = D := diagonal_transpose _
  have hu : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := U.property.1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [X]
    rw [transpose_mul, ht, ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, hd]
    exact hs
  · have hp : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
    exact hp.mul_mul_conjTranspose_same _
  · dsimp only [S, X]
    simp only [Matrix.mul_assoc] at hs ⊢
    rw [← Matrix.mul_assoc (star U : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ), hu, one_mul, ← Matrix.mul_assoc D D, hd]
    exact hs
