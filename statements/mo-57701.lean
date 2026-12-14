import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Graded-commutativity of the exterior algebra

Source: https://mathoverflow.net/questions/57701 (comment on the question).

In discussing Poincaré duality and graded-commutativity of pairings in intersection cohomology
versus de Rham cohomology, a comment recalls that the exterior product of differential forms is
graded-commutative.

This formalization states graded-commutativity in the exterior algebra `ExteriorAlgebra R M` over
any commutative ring `R` and `R`-module `M`:
1. For all `x, y : M`, `ι R x * ι R y = -(ι R y * ι R x)`.
2. For any lists `xs, ys : List M` of generators, the wedge products
   `wedgeList R xs := (xs.map (ExteriorAlgebra.ι R)).prod` satisfy
   `wedgeList R xs * wedgeList R ys = (-1 : R) ^ (xs.length * ys.length) • (wedgeList R ys * wedgeList R xs)`.

Credit: @yhay81

Not stated here: the main question on Poincaré duality for intersection cohomology of a projective
complex algebraic variety and self-duality of the intersection complex `IC_X`.
-/

namespace OMA.S_mo_57701

/-- The exterior product of a list of vectors in `ExteriorAlgebra R M`. -/
def wedgeList (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (xs : List M) : ExteriorAlgebra R M :=
  (xs.map (ExteriorAlgebra.ι R)).prod

/-- Graded-commutativity of the exterior product in `ExteriorAlgebra R M`: degree-1 generators
anticommute, and products of lengths `p` and `q` commute up to `(-1)^(p * q)`. -/
theorem main :
    ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M],
      (∀ x y : M, ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
        -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x)) ∧
      (∀ xs ys : List M,
        wedgeList R xs * wedgeList R ys =
          (-1 : R) ^ (xs.length * ys.length) • (wedgeList R ys * wedgeList R xs)) := by
  sorry

end OMA.S_mo_57701
