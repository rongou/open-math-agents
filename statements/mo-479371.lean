import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Conormal differential map I/I^2 -> Omega_{P/R} \otimes_P (P/I)
Source: https://mathoverflow.net/questions/479371 (question body)

The question discusses the Stacks Project's naive cotangent complex
`I / I^2 → Ω_{P/R} ⊗_P (P/I)` for a surjection `P → S = P/I` of `R`-algebras.

We state that for any commutative ring `R`, commutative `R`-algebra `P`, and
ideal `I : Ideal P`, the map `x ↦ KaehlerDifferential.D R P x ⊗ₜ[P] (1 : P ⧸ I)`
from `P` to `KaehlerDifferential R P ⊗[P] (P ⧸ I)` is `P`-linear when
restricted to `I` and vanishes on `I ^ 2`, so it descends to a well-defined
`(P ⧸ I)`-linear conormal differential `I / I^2 → Ω_{P/R} ⊗_P (P/I)`.

Credit: @yhay81

Not stated: the full cotangent complex `L_{S/R}` or its 1-truncation
equivalence with the naive cotangent complex.
-/
namespace OMA.S_mo_479371

open scoped TensorProduct

theorem main :
    ∀ (R P : Type) [CommRing R] [CommRing P] [Algebra R P] (I : Ideal P),
      (∀ x ∈ I ^ 2,
        KaehlerDifferential.D R P x ⊗ₜ[P] (1 : P ⧸ I) = 0) ∧
      (∀ (p : P) (a : P), a ∈ I →
        KaehlerDifferential.D R P (p * a) ⊗ₜ[P] (1 : P ⧸ I) =
          p • (KaehlerDifferential.D R P a ⊗ₜ[P] (1 : P ⧸ I))) := by
  sorry

end OMA.S_mo_479371
