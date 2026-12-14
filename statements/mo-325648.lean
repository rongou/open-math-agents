import Mathlib

/-!
# An irreducible fibre product of geometrically irreducible curves that is not geometrically irreducible
Source: https://mathoverflow.net/questions/325648
The asker wonders whether, for geometrically irreducible normal curves `X, Y, Z` over a field `k` and
morphisms `f : X → Z`, `g : Y → Z` with `X ×_Z Y` irreducible, the fibre product must be geometrically
irreducible. We answer in the negative with an explicit counterexample over `k = ℝ`:
`X = Y = Z = 𝔸¹_ℝ = Spec ℝ[x]`, `f` given by `t ↦ x²` and `g` by `t ↦ -x²`.
The fibre product is `Spec ℝ[x,y]/(x² + y²)`, which is irreducible (since `x² + y²` is irreducible over
`ℝ`) but becomes the union of the two lines `y = ± i x` over `ℂ`.
Here `X`, `Y`, `Z` are affine lines (smooth, hence normal, geometrically irreducible curves); the
morphisms are not étale (the answer for étale morphisms is not addressed).
-/

namespace OMA.S_mo_325648

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

/-- The structure morphism `𝔸¹_ℝ → Spec ℝ`. -/
noncomputable def str : Spec (CommRingCat.of ℝ[X]) ⟶ Spec (CommRingCat.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ[X]))

/-- The morphism `𝔸¹ → 𝔸¹` given on rings by `t ↦ c * x ^ 2`. -/
noncomputable def sqMap (c : ℝ) : Spec (CommRingCat.of ℝ[X]) ⟶ Spec (CommRingCat.of ℝ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (C c * X ^ 2 : ℝ[X])).toRingHom)

theorem main :
    GeometricallyIrreducible str ∧ sqMap 1 ≫ str = str ∧ sqMap (-1) ≫ str = str ∧
    IrreducibleSpace ↥(Limits.pullback (sqMap 1) (sqMap (-1))) ∧
    ¬ GeometricallyIrreducible (Limits.pullback.fst (sqMap 1) (sqMap (-1)) ≫ str) := by
  sorry

end OMA.S_mo_325648
