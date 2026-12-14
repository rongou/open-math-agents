import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Finiteness.Defs

namespace OMA.S_mo_257791

open scoped TensorProduct

/--
MO 257791 asks whether a morphism `f : X → Y` with finite unramified diagonal and finite
maps on (completed) local rings at every point `x ∈ X` over `y ∈ Y` must be finite.

As Piotr Achinger pointed out in the discussion (and the OP confirmed in the Edit), the
answer is NO even for affine open immersions such as `Spec(ℚ[X, X⁻¹]) → Spec(ℚ[X])`:
1. The diagonal multiplication map `S ⊗[R] S →ₐ[R] S` is bijective (so the diagonal is an
   isomorphism, hence finite and unramified).
2. At every prime ideal `P` of `S`, the local ring map `R_{P ∩ R} → S_P` is an isomorphism
   (hence finite, and likewise on completions).
3. Nevertheless, `S = ℚ[X, X⁻¹]` is not a finite `R = ℚ[X]`-module.

This statement encodes the affirmative claim for commutative rings `R → S`, which is
disproved in `OMA.disproof`.

Credit: @yhay81
-/
theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
      Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)) →
      (∀ (P : Ideal S) [P.IsPrime],
        Nonempty (Localization.AtPrime (P.comap (algebraMap R S)) ≃ₐ[R]
          Localization.AtPrime P)) →
      Module.Finite R S := by
  sorry

end OMA.S_mo_257791
