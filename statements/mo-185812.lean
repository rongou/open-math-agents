import Mathlib

/-!
# Weakly mixing representations of property (T) groups outside the regular representation

Source: https://mathoverflow.net/questions/185812

Question: does every countable group `G` with Kazhdan's property (T) have a faithful, weakly mixing
unitary representation that is not weakly contained in its left regular representation `λ_G`?
`main` states that it does, for every countably infinite property (T) group. A finite group has
property (T), but its only weakly mixing representation is the zero representation, so the
question concerns infinite groups.

Context (not used in `main`): as noted in the comments on the question, faithfulness costs
nothing (replace `π` by `π ⊕ λ_G`), and for a non-amenable group without property (T), Bekka and
Valette (Math. Z. 212 (1993)) give a weakly mixing amenable representation, which is not weakly
contained in `λ_G`; so property (T) groups are the open case. A comment there also records as open
whether some non-amenable group has all of its unitary representations weakly contained in
`λ_G ⊕ 1_G`; for a property (T) group whose only finite-dimensional representations are trivial,
that property is exactly the failure of `main` for this group.

Conventions:
* A unitary representation of the discrete group `G` on a complex Hilbert space `H` is a group
  homomorphism `G →* unitary (H →L[ℂ] H)`; it is faithful when it is injective.
* Weakly mixing: there is no nonzero finite-dimensional invariant subspace.
* Weak containment in `λ_G` (Bekka, de la Harpe and Valette, Definition F.1.1): every diagonal
  coefficient `g ↦ ⟨π(g)ξ, ξ⟩` is a limit, uniformly on finite sets, of finite sums of diagonal
  coefficients `g ↦ ⟨λ(g)η, η⟩ = ∑_x η(g⁻¹x) conj(η(x))` with `η ∈ ℓ²(G)`. Mathlib's inner product
  is conjugate-linear in its first argument, so `⟨π(g)ξ, ξ⟩` is written `⟪ξ, π(g) ξ⟫`.
* Property (T): every unitary representation with almost invariant unit vectors has a nonzero
  invariant vector. Hilbert spaces are taken in `Type`, which loses no generality.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_185812

open scoped InnerProductSpace

/-- A unitary representation is weakly mixing: it has no nonzero finite-dimensional invariant
subspace. -/
def IsWeaklyMixingRep {G : Type} [Group G] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ V : Submodule ℂ H, FiniteDimensional ℂ V →
    (∀ g : G, ∀ v ∈ V, (π g : H →L[ℂ] H) v ∈ V) → V = ⊥

/-- `π` is weakly contained in the left regular representation of `G`: each diagonal coefficient
of `π` is approximated, uniformly on finite sets, by finite sums of diagonal coefficients
`g ↦ ∑_x conj(η(x)) η(g⁻¹x)` of `λ_G`, with `η` square-summable. -/
def IsWeaklyContainedInRegular {G : Type} [Group G] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ ξ : H, ∀ F : Finset G, ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → G → ℂ),
    (∀ i, Summable fun x => ‖η i x‖ ^ 2) ∧
    ∀ g ∈ F, ‖⟪ξ, (π g : H →L[ℂ] H) ξ⟫_ℂ -
      ∑ i, ∑' x, (starRingEnd ℂ) (η i x) * η i (g⁻¹ * x)‖ < ε

/-- Kazhdan's property (T) for a discrete group: every unitary representation with almost
invariant unit vectors has a nonzero invariant vector. -/
def HasPropertyT (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* unitary (H →L[ℂ] H)),
    (∀ F : Finset G, ∀ ε : ℝ, 0 < ε →
      ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ g ∈ F, ‖(π g : H →L[ℂ] H) ξ - ξ‖ < ε) →
    ∃ ξ : H, ξ ≠ 0 ∧ ∀ g : G, (π g : H →L[ℂ] H) ξ = ξ

theorem main :
    ∀ (G : Type) [Group G] [Countable G] [Infinite G], HasPropertyT G →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : G →* unitary (H →L[ℂ] H)),
        Function.Injective π ∧ IsWeaklyMixingRep π ∧ ¬ IsWeaklyContainedInRegular π := by
  sorry

end OMA.S_mo_185812
