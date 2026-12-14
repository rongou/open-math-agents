import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Star.StarAlgHom

/-!
# Direct-sum pairing of *-algebra homomorphisms preserves injectivity

Source: https://mathoverflow.net/questions/374132 (comment by Mikael de la Salle on the question).

In constructing counterexamples to Brown measure convergence via tracial ultraproducts, the
comment observes that pairing a fixed injective `*-homomorphism` `φ : R → M` with an arbitrary
`*-homomorphism` `ψ : R → N` (or a family `ψ_i : R → N_i`) into the direct sum `M × N` yields an
injective `*-homomorphism` `r ↦ (φ r, ψ r)`. We state this for any commutative star ring `K`,
star `K`-algebras `R, M, N` (and an arbitrary family `N_i`), and `StarAlgHom K` maps: if `φ` is
injective, then the paired `*-homomorphism` `R →⋆ₐ[K] M × N` (and `R →⋆ₐ[K] M × ∀ i, N i`)
exists with the expected coordinate projections and is injective.

Credit: @yhay81

Not stated here: Brown measures, tracial ultraproducts of finite von Neumann algebras, or
weak convergence of spectral measures.
-/

namespace OMA.S_mo_374132

theorem main :
    ∀ (K R M N : Type) [CommSemiring K] [StarRing K]
      [Semiring R] [Algebra K R] [Star R]
      [Semiring M] [Algebra K M] [Star M]
      [Semiring N] [Algebra K N] [Star N]
      (φ : R →⋆ₐ[K] M) (ψ : R →⋆ₐ[K] N),
      Function.Injective φ →
      (∃ Φ : R →⋆ₐ[K] M × N,
        Function.Injective Φ ∧ ∀ r : R, Φ r = (φ r, ψ r)) ∧
      (∀ (ι : Type) (F : ι → Type) [∀ i, Semiring (F i)] [∀ i, Algebra K (F i)]
        [∀ i, Star (F i)] (ψs : ∀ i, R →⋆ₐ[K] F i),
        ∃ Ψ : R →⋆ₐ[K] M × (∀ i, F i),
          Function.Injective Ψ ∧ ∀ r : R, Ψ r = (φ r, fun i => ψs i r)) := by
  sorry

end OMA.S_mo_374132
