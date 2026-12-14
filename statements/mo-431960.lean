import Mathlib

/-!
# Fiberwise factorization need not descend to the base

Source: https://mathoverflow.net/questions/431960

In affine coordinates take both sources to be the base, with coordinate
ring `A = ℤ/4ℤ`, and take the ambient scheme to have coordinate ring
`B = A[ε]/(ε²)`. Surjective coordinate maps give closed immersions.
On each fiber their reductions are equal, although there is no
factorization over `A`. The affine fiber maps are represented by their
composites with the residue quotient of `A`.
-/

namespace OMA.S_mo_431960

abbrev A := ZMod 4
abbrev B := TrivSqZeroExt A A

theorem main : ∃ f g : B →ₐ[A] A,
    Function.Surjective f ∧ Function.Surjective g ∧
    (∀ (p : Ideal A), p.IsPrime →
      (Ideal.Quotient.mk p).comp f.toRingHom = (Ideal.Quotient.mk p).comp g.toRingHom) ∧
    ¬ ∃ h : A →ₐ[A] A, h.comp g = f := by
  sorry

end OMA.S_mo_431960
