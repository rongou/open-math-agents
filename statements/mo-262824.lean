import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Ring.Center

/-!
# Center of the universal enveloping algebra of a Lie algebra

Source: https://mathoverflow.net/questions/262824 (comment on the question:
"the center of U(L), which consists of all operators that commute with
everything in U(L)").

For a commutative ring `R` and an `R`-Lie algebra `L`, an element `z` of the
universal enveloping algebra `UniversalEnvelopingAlgebra R L` lies in its
center `Subring.center (UniversalEnvelopingAlgebra R L)` if and only if `z`
commutes with every generator `UniversalEnvelopingAlgebra.ι R x` for `x : L`.

Credit: @yhay81

Not stated: algorithms for computing Casimir operators, index vs. rank of a
Lie algebra, or explicit Casimir elements for `so(3,2)` or `su(2)`.
-/

namespace OMA.S_mo_262824

/-- An element of `UniversalEnvelopingAlgebra R L` is central if and only if it
commutes with every generator `UniversalEnvelopingAlgebra.ι R x`. -/
theorem main :
    ∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
      (z : UniversalEnvelopingAlgebra R L),
      z ∈ Subring.center (UniversalEnvelopingAlgebra R L) ↔
        ∀ x : L, z * UniversalEnvelopingAlgebra.ι R x =
          UniversalEnvelopingAlgebra.ι R x * z := by
  sorry

end OMA.S_mo_262824
