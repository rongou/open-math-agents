import Mathlib

/-!
# Is `Spec A⟦t⟧ → Spec A` universally open with connected fibers for a coherent ring `A`?

Source: https://mathoverflow.net/questions/291502
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 291502, 2018). Let `A` be a coherent ring and consider the morphism
`Spec A⟦t⟧ → Spec A`, which is flat. Is it universally open? Does it have connected fibers? The
asker notes that both are easy when `A` is noetherian, but that in general
`A⟦t⟧ ⊗_A k ≠ k⟦t⟧` for `k = A / 𝔪`, so the noetherian argument does not apply.

Formalized here: both questions, with the affirmative answers, as one conjunction. `main` states
that for every coherent ring `A` the morphism is universally open and every fiber is connected. A
disproof is a coherent ring `A` together with either an `A`-algebra `B` for which
`Spec (B ⊗_A A⟦t⟧) → Spec B` is not an open map, or a prime `𝔭` of `A` whose fiber is not connected.

Conventions:
* A commutative ring `A` is coherent when every finitely generated ideal of `A` is finitely
  presented as an `A`-module (`IsCoherentRing`).
* A morphism of schemes `X → Spec A` is universally open when every base change along a morphism
  `T → Spec A` is open. Openness is local on `T`, so it suffices to take `T = Spec B` affine; the
  base change of `Spec A⟦t⟧ → Spec A` is then `Spec (B ⊗_A A⟦t⟧) → Spec B`, induced by the ring map
  `B → B ⊗_A A⟦t⟧`, `b ↦ b ⊗ 1`. Taking `B = A` recovers the map itself.
* The fiber over a prime `𝔭` of `A` is the preimage of the point `𝔭` under
  `Spec A⟦t⟧ → Spec A`, with the subspace topology; it is homeomorphic to the underlying space of
  the scheme-theoretic fiber `Spec (A⟦t⟧ ⊗_A κ(𝔭))`. Every fiber is nonempty, because evaluation at
  `t = 0` is a retraction `A⟦t⟧ → A`, so connected (`IsConnected`, which includes nonempty) is the
  usual notion here.
-/

namespace OMA.S_mo_291502

open TensorProduct

/-- A commutative ring is coherent when every finitely generated ideal is finitely presented. -/
def IsCoherentRing (A : Type) [CommRing A] : Prop :=
  ∀ I : Ideal A, I.FG → Module.FinitePresentation A I

/-- For a coherent ring `A`, the morphism `Spec A⟦t⟧ → Spec A` is universally open (for every
`A`-algebra `B`, the map `Spec (B ⊗_A A⟦t⟧) → Spec B` is open) and all of its fibers are
connected. -/
theorem main :
    ∀ (A : Type) [CommRing A], IsCoherentRing A →
      (∀ (B : Type) [CommRing B] [Algebra A B],
          IsOpenMap (PrimeSpectrum.comap (algebraMap B (B ⊗[A] PowerSeries A)))) ∧
        ∀ 𝔭 : PrimeSpectrum A,
          IsConnected (PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {𝔭}) := by
  sorry

end OMA.S_mo_291502
