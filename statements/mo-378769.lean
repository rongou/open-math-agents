import Mathlib

/-!
# Cancellation property of vector bundles on non-proper varieties

Asked by user127776 on MathOverflow
https://mathoverflow.net/questions/378769

If X is a proper variety over a field k and E, F, G are vector bundles on
X ×ₖ 𝔸¹ₖ, does an isomorphism E ⊕ F ≅ G ⊕ F imply E ≅ G?

The first paragraph says proper varieties over a field. Here a variety is an
integral scheme of finite type over that field, with finite type and
separatedness already included in the properness of its structure morphism.
The same paragraph asks to replace X by X × 𝔸¹. This is the relative affine
line over X, formed by base change from the affine line over k. A vector
bundle means a finite-rank locally free sheaf of modules. The direct sums
and isomorphisms in the first paragraph are taken in the category of
structure-sheaf modules on that relative affine line.

For a prospective refutation, the two affine charts of a proper rational
curve can be taken to have coordinate rings k[s³,s⁴,s⁵] and k[s⁻¹].
Trivial bundles on the charts can be glued by the invertible Laurent matrix
`(1 + s U)(1 + s² L_A)`, where the only nonzero blocks of `U` and `L_A`
are the upper-right identity and the lower-left matrix `A`, respectively.

Controls run over 𝔽₃[t] with `f = t(t - 1)` and `a = 1 + t`. For the
matrices `A = [[0, 0], [a, f]]` and `B = [[0, 0], [1, f]]`, exhaustive
enumeration found 6, 6, and 4 invertible intertwiners at t = 0, 1, and 2.
A separate enumeration found no pair of nonzero constant diagonal entries
satisfying both specializations at t = 0 and t = 1. A coefficientwise check
verified `P (A ⊕ [f]) = (B ⊕ [f]) P` and `det P = 1` for
`P = [[1, 0, 0], [1, a, 1], [a, f, a]]`.

Not stated here: the second paragraph asks whether stabilization by a reflexive
sheaf can be replaced by stabilization by a vector bundle. The first paragraph
is the cancellation question named in the title.
-/

namespace OMA.S_mo_378769

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A vector bundle admits finite free trivializations on open neighborhoods. -/
def IsVectorBundle {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens) (_ : y ∈ U) (n : ℕ),
    Nonempty (M.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
      (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p],
      let Y := AffineSpace (ULift.{u} (Fin 1)) X
      ∀ E F G : Y.Modules,
        IsVectorBundle E → IsVectorBundle F → IsVectorBundle G →
        Nonempty ((E ⊞ F) ≅ (G ⊞ F)) → Nonempty (E ≅ G) := by
  sorry

end OMA.S_mo_378769
