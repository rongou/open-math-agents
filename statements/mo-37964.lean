import Mathlib

/-!
# extending local modules to global modules

Source: MathOverflow question 37964, "extending local modules to global modules",
https://mathoverflow.net/questions/37964 (not formalized; open in the source).
Listed on the desk as https://lefttosolve.com/p/mo-37964

The source's question, in its own words: let `X` be a scheme and `x ∈ X`. Consider the functor
`Qcoh(X) → 𝒪_{X,x}-Mod`, `M ↦ M_x`. Does it have a right inverse? I.e. is there, for every
`𝒪_{X,x}`-module `N`, a (functorial) quasi-coherent `𝒪_X`-module `M` with a natural isomorphism
`M_x ≅ N`? The source records that the answer is yes when `X` is quasi-separated, and that the
general case is open.

Which part is stated. The stated claim is the functorial reading of the question: for every
scheme `X` and every point `x` there is a functor `F` from `𝒪_{X,x}`-modules to `𝒪_X`-modules,
with quasi-coherent values, and an `𝒪_{X,x}`-linear isomorphism `e N : (F N)_x ≃ N` that is
natural in `N`. This is exactly "the restriction-to-stalk functor has a right inverse up to natural
isomorphism". The objectwise reading (for each `N` some quasi-coherent `M` with `M_x ≅ N`, with no
functoriality) is weaker and follows from `main`; it is not stated separately. The parenthetical
"(functorial)" in the source is why the functorial reading is chosen. A reviewer who prefers the
objectwise reading should replace `main` by the existence of a quasi-coherent `M` with an
`𝒪_{X,x}`-linear isomorphism `M_x ≃ N` for each `N`.

Conventions.
- `𝒪_{X,x}` is the stalk at `x` of the structure sheaf `X.ringCatSheaf`, taken as a ring
  (`TopCat.Presheaf.stalk` in `RingCat`).
- `𝒪_X`-modules are Mathlib's `Scheme.Modules X` (sheaves of modules over the structure sheaf),
  and quasi-coherence is Mathlib's `IsQuasicoherent` for them.
- `M_x` is the stalk at `x` of the underlying sheaf of abelian groups of `M`, with the
  `𝒪_{X,x}`-module structure given by Mathlib's `PresheafOfModules` stalk action.
- The naturality condition says that `e` commutes with the stalk maps induced by the
  `𝒪_{X,x}`-linear maps `f : N ⟶ N'` through `F.map f`.
- Universes: `X : Scheme.{u}` and the modules live in `ModuleCat.{u}`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace OMA.S_mo_37964

/-- For every scheme `X` and point `x`, there is a functor `F` from `𝒪_{X,x}`-modules to
quasi-coherent `𝒪_X`-modules together with `𝒪_{X,x}`-linear isomorphisms `(F N)_x ≃ N`
natural in `N`. -/
theorem main : ∀ (X : Scheme.{u}) (x : X),
    ∃ F : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x) ⥤ X.Modules,
      (∀ N, (F.obj N).IsQuasicoherent) ∧
      ∃ e : ∀ N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x),
          TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (F.obj N).1.presheaf x ≃ₗ[
            TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x] N,
        ∀ (N N' : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x))
          (f : N ⟶ N')
          (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (F.obj N).1.presheaf x),
          e N' ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((Scheme.Modules.toPresheaf X).map (F.map f)) s) = f (e N s) := by
  sorry

end OMA.S_mo_37964
