import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Spanning criterion via nonvanishing wedge product in a 2-dimensional vector space

Source: https://mathoverflow.net/questions/412382 (question body, Remark).

In the remark for `m = 1`, the question observes that if two vectors `a(x), b(x)` generate the
2-dimensional fiber `Ω¹_{X, x}`, then their wedge product `a(x) ∧ b(x)` is nonzero and generates
`∧² Ω¹_{X, x}`. We state this equivalence for any field `K` and any two vectors `a, b : Fin 2 → K`:
`Submodule.span K ({a, b} : Set (Fin 2 → K)) = ⊤` if and only if
`ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0`, and equivalently `a 0 * b 1 - a 1 * b 0 ≠ 0`.

Credit: @yhay81

Not stated here: global generation of `S^m Ω¹_X` for `m ≥ 2` or base-point freeness of `|K_X|`
on smooth complex projective surfaces of general type.
-/

namespace OMA.S_mo_412382

theorem main :
    ∀ (K : Type) [Field K] (a b : Fin 2 → K),
      (Submodule.span K ({a, b} : Set (Fin 2 → K)) = ⊤ ↔
        ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0) ∧
      (ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0 ↔
        a 0 * b 1 - a 1 * b 0 ≠ 0) := by
  sorry

end OMA.S_mo_412382
