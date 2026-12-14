import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Coherent cohomological dimension and affine morphisms

Source: https://mathoverflow.net/questions/342149

The question asks whether a surjective affine morphism `f : X → Y` of (quasiprojective,
in particular separated) varieties must preserve the coherent cohomological dimension
`cd(X) = cd(Y)`. Since `cd(X) = 0` if and only if `X` is affine, this would in particular
imply that if `f : X → Y` is a surjective affine morphism from an affine scheme `X` to a
separated scheme `Y`, then `Y` must also be affine. We formalize this consequence and
disprove it using the surjective affine morphism `Spec(ℂ[x,y]_x × ℂ[x,y]_y) → 𝔸²_ℂ \ {0}`.

Credit: @yhay81
-/

namespace OMA.S_mo_342149

open AlgebraicGeometry

/-- If `f : X ⟶ Y` is a surjective affine morphism from an affine scheme `X` to a
separated scheme `Y`, must `Y` also be affine (as `cd(X) = cd(Y) = 0` would imply)? -/
theorem main :
    ∀ (X Y : Scheme.{0}) (f : X ⟶ Y),
      IsAffine X →
      Scheme.IsSeparated Y →
      IsAffineHom f →
      Function.Surjective f.base →
      IsAffine Y := by
  sorry

end OMA.S_mo_342149
