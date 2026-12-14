import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Index

/-!
# Conway big picture for congruence subgroups of SL₃(ℤ)

Source: https://mathoverflow.net/questions/375573 (question body).
Credit: @yhay81

In the question, the author considers the higher-rank congruence subgroups `Γ₀(N)` of
`SL₃(ℤ)` consisting of matrices whose last row has the form `(0, 0, *) mod N` (i.e.
`(N : ℤ) ∣ M 2 0` and `(N : ℤ) ∣ M 2 1`).

We state that for every positive integer `N ≥ 1`, the set
`{M : Matrix.SpecialLinearGroup (Fin 3) ℤ | (N : ℤ) ∣ M.1 2 0 ∧ (N : ℤ) ∣ M.1 2 1}`
is the carrier of a finite-index subgroup `Γ₀(N) ≤ SL₃(ℤ)` (satisfies `Subgroup.FiniteIndex`).

Not stated here: a Conway "Big Picture" interpretation for Hecke operators and normalizers
of `Γ₀(N)` in `SL₃(ℤ)`.
-/

namespace OMA.S_mo_375573

/-- For every `N ≥ 1`, the set of matrices in `SL₃(ℤ)` with last row `(0, 0, *) mod N`
forms a subgroup of `SL₃(ℤ)` of finite index. -/
theorem main :
    ∀ N : ℕ, 1 ≤ N →
      ∃ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ),
        (∀ M, M ∈ Γ ↔ (N : ℤ) ∣ M.1 2 0 ∧ (N : ℤ) ∣ M.1 2 1) ∧
        Γ.FiniteIndex := by
  sorry

end OMA.S_mo_375573
