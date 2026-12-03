import Mathlib

/-!
# MathOverflow 512323

Source: https://mathoverflow.net/questions/512323

Let `X` be an affine scheme and `F` a quasi-coherent sheaf on `X`.
Higher Cech cohomology of `F` vanishes for covers by basic opens
`D(f_i)`, and even for (possibly infinite) covers by quasicompact opens.
Does `H^p(U, F) = 0` for all `p > 0` still hold for every open cover `U`
of `X`?
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules

namespace OMA.S_mo_512323

theorem main :
    ∀ (X : Scheme) [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
      {ι : Type} (U : ι → X.Opens),
      iSup U = ⊤ →
      ∀ p : ℕ, 0 < p →
        IsZero
          (((cechComplexFunctor (fun i => U i)).obj
              ((toPresheaf X).obj F)).homology p) := by
  sorry

end OMA.S_mo_512323
