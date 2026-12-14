import OMAStatements.S_mo_386935
import Mathlib

-- Schur product theorem applied to P - aI, Q - bI and the identity.
theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have h1 : (1 : Matrix n n ℝ).PosSemidef := Matrix.PosSemidef.one
  have e : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)
      = Matrix.hadamard (P - a • 1) (Q - b • 1)
        + (b • Matrix.hadamard (P - a • 1) 1 + a • Matrix.hadamard 1 (Q - b • 1)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.hadamard]
      ring
    · simp [Matrix.hadamard, Matrix.one_apply, h]
  rw [e]
  exact (hP.hadamard hQ).add (((hP.hadamard h1).smul hb).add ((h1.hadamard hQ).smul ha))
