import Mathlib

namespace OMA.S_mo_256278

/-- Faithfully flat descent for finite generation of modules (the finiteness half of
faithfully flat descent for dualizable modules): if `B` is a faithfully flat `A`-algebra
and `M` is an `A`-module such that `B ⊗[A] M` is finitely generated over `B`, then `M`
is finitely generated over `A`. -/
theorem main :
    ∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
      [AddCommGroup M] [Module A M],
      Module.Finite B (TensorProduct A B M) →
      Module.Finite A M := by
  sorry

end OMA.S_mo_256278
