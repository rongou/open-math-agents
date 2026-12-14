import Mathlib.RingTheory.Norm.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Norm Subgroups in Towers of Finite Field Extensions

Source: https://mathoverflow.net/questions/321002 (question body).
For a finite extension `L / K` and an intermediate extension `E` (`K ⊆ E ⊆ L`, such as the
maximal abelian subextension `L^{ab}`), the question defines `N_L` (resp. `N_E`) as the image
of the field norm map from `Lˣ` (resp. `Eˣ`) to `Kˣ`, noting that `N_L` is a subgroup of `Kˣ`
(and by transitivity of the norm, `N_L ≤ N_E`).

Conventions: `K → E → L` is a tower of finite field extensions given by
`[Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]`
with `[FiniteDimensional K E]` and `[FiniteDimensional E L]`. The field norm is
`Algebra.norm K`.

Credit: @yhay81

Not stated here: openness and finite index of `N_L` for local fields, and the norm limitation
theorem `N_L = N_{L^{ab}}`.
-/

namespace OMA.S_mo_321002

/-- For a tower of finite field extensions `K → E → L`, the image of `Lˣ` under
`Algebra.norm K` is a subgroup of `Kˣ` contained in the image of `Eˣ` under `Algebra.norm K`. -/
theorem main :
    ∀ (K E L : Type) [Field K] [Field E] [Field L]
      [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
      [FiniteDimensional K E] [FiniteDimensional E L],
      (∃ NL : Subgroup Kˣ, ∀ k : Kˣ, k ∈ NL ↔ ∃ x : Lˣ, Algebra.norm K (x : L) = (k : K)) ∧
      (∀ x : Lˣ, ∃ y : Eˣ, Algebra.norm K (y : E) = Algebra.norm K (x : L)) := by
  sorry

end OMA.S_mo_321002
