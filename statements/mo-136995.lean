import Mathlib

namespace OMA.S_mo_136995

open TensorProduct

/-- For a closed immersion `Spec(R/I) ↪ Spec(R)`, another closed subscheme
    `Spec(R/J) ↪ Spec(R)` with scheme-theoretic intersection
    `Spec((R/I) ⊗_R (R/J))`, and any `R`-module `E` (MathOverflow 136995),
    there exists a canonical `R`-linear pullback map
    `Hom_R(R/J, E) → Hom_{R/I}((R/I) ⊗_R (R/J), (R/I) ⊗_R E)`
    acting on pure tensors by `f ↦ (s ⊗ x ↦ s ⊗ f x)`. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (I J : Ideal R)
      (E : Type*) [AddCommGroup E] [Module R E],
      ∃ Φ : (R ⧸ J →ₗ[R] E) →ₗ[R]
          ((R ⧸ I) ⊗[R] (R ⧸ J) →ₗ[R ⧸ I] (R ⧸ I) ⊗[R] E),
        ∀ (f : R ⧸ J →ₗ[R] E) (s : R ⧸ I) (x : R ⧸ J),
          Φ f (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x := by
  sorry

end OMA.S_mo_136995
