import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Equivariant Hilbert schemes of points

Source: https://mathoverflow.net/questions/264483 (second comment on the question).
Credit: @yhay81

In the comments on the question, the commenter remarks that for a subgroup `G ≤ SL₂(ℂ)`,
every element of `G` preserves the standard area / symplectic 2-form `β = dx ∧ dy` on `ℂ²`
(which acts on pairs of vectors `v, w` by `β(v, w) = v₀ w₁ - v₁ w₀`).

We state this over any commutative ring `R`:
1. For every `2 × 2` matrix `A : Matrix (Fin 2) (Fin 2) R` and all `v, w : Fin 2 → R`,
   `β (A.mulVec v) (A.mulVec w) = A.det * β v w`.
2. In particular, `A` preserves `β` on all pairs `v, w` if and only if `A.det = 1`, and
   every `A : Matrix.SpecialLinearGroup (Fin 2) R` preserves `β`.

Not stated here: whether the morphism `f : Hilb^r([X]) → Sym^r(X)` on equivariant Hilbert
schemes of points is semismall or a symplectic resolution.
-/

namespace OMA.S_mo_264483

/-- The standard alternating bilinear 2-form `dx ∧ dy` on `Fin 2 → R`. -/
def areaForm {R : Type} [CommRing R] (v w : Fin 2 → R) : R :=
  v 0 * w 1 - v 1 * w 0

/-- For any commutative ring `R`, a `2 × 2` matrix `A` scales `areaForm` by `A.det`,
preserves `areaForm` iff `A.det = 1`, and every element of `SL₂(R)` preserves `areaForm`. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R),
        areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w) ∧
      (∀ (A : Matrix (Fin 2) (Fin 2) R),
        (∀ v w : Fin 2 → R, areaForm (A.mulVec v) (A.mulVec w) = areaForm v w) ↔
          A.det = 1) ∧
      (∀ (A : Matrix.SpecialLinearGroup (Fin 2) R) (v w : Fin 2 → R),
        areaForm (A.1.mulVec v) (A.1.mulVec w) = areaForm v w) := by
  sorry

end OMA.S_mo_264483
