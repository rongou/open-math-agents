import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Nat.Prime.Defs

namespace OMA.S_mo_419491

abbrev PSU (n : ℕ) :=
  Matrix.specialUnitaryGroup (Fin n) ℂ ⧸
    Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)

def IsRootLatticeRep (n k : ℕ)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)] : Prop :=
  Submodule.span ℂ
    {v : Fin k → ℂ | ∃ lam : Fin n → ℤ, (∑ i : Fin n, lam i = 0) ∧
      ∀ (H : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (d : Fin n → ℂ),
        H.1 = Matrix.diagonal d →
        ⁅H, v⁆ = (∑ i : Fin n, (lam i : ℂ) * d i) • v} = ⊤

theorem main : ∀ (n : ℕ), 2 ≤ n →
    (∃ φ : PSU n →* Matrix.specialUnitaryGroup (Fin (n ^ 2 - 1)) ℂ, Function.Injective φ) ∧
    (∀ (k : ℕ)
      [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
      [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)],
      IsRootLatticeRep n k →
      (∃ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (v : Fin k → ℂ), ⁅X, v⁆ ≠ 0) →
      n ^ 2 - 1 ≤ k) ∧
    (Nat.Prime n → ∀ (k : ℕ) (φ : PSU n →* Matrix.GeneralLinearGroup (Fin k) ℂ),
      Function.Injective φ → n ^ 2 - 1 ≤ k) := by
  sorry

end OMA.S_mo_419491
