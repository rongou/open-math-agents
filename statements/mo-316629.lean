import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.S_mo_316629

open Matrix

noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Aᵀ * A).trace

noncomputable def spdLog {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc Real.log X

noncomputable def spdInvSqrt {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc (fun t : ℝ => (Real.sqrt t)⁻¹) Y

noncomputable def dLE {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobNorm (spdLog X - spdLog Y)

noncomputable def dR {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobNorm (spdLog (spdInvSqrt Y * X * spdInvSqrt Y))

theorem main :
    (∀ {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ),
      X.PosDef → Y.PosDef → Commute X Y → dLE X Y = dR X Y) ∧
    (∀ {n : ℕ} (X Y L : Matrix (Fin n) (Fin n) ℝ),
      X.PosDef → Y.PosDef → IsUnit L.det →
      dR (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y) ∧
    (∀ {n : ℕ} (X Y Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      X.PosDef → Y.PosDef → Q * Qᵀ = 1 → 0 < c →
      dLE ((c • Q) * X * (c • Q)ᵀ) ((c • Q) * Y * (c • Q)ᵀ) = dLE X Y) ∧
    (∃ (X Y L : Matrix (Fin 2) (Fin 2) ℝ),
      X.PosDef ∧ Y.PosDef ∧ IsUnit L.det ∧
      dLE X Y ≠ dR X Y ∧ dLE (L * X * Lᵀ) (L * Y * Lᵀ) ≠ dLE X Y) := by
  sorry

end OMA.S_mo_316629
