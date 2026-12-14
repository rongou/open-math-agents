import Mathlib

namespace OMA.S_mo_278216

/-- Faithful flatness criterion underlying the faithfulness of pullback `π*` along a flat
morphism whose spectrum map covers every maximal ideal: if `B` is a flat `A`-algebra such that
every maximal ideal of `A` is the contraction of a prime ideal of `B`, then the base-change
functor `M ↦ B ⊗[A] M` is faithful on `A`-linear maps. -/
theorem main :
    ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B],
      (∀ m : Ideal A, m.IsMaximal →
        ∃ p : Ideal B, p.IsPrime ∧ Ideal.comap (algebraMap A B) p = m) →
      ∀ {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        (f g : M →ₗ[A] N),
        LinearMap.lTensor B f = LinearMap.lTensor B g → f = g := by
  sorry

end OMA.S_mo_278216
