import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Uniqueness of rational descent for finite-dimensional group representations (Noether-Deuring)

Source: https://mathoverflow.net/questions/196022

The asker asks about classifying finite-dimensional Q-representations of a semisimple algebraic
group G whose base change to C is a given representation. As explained in the comments on the
question, for any infinite field `k`, any field extension `K / k`, and any two finite-dimensional
`k`-representations `V, W` of a group `G`, the locus of isomorphisms inside the `k`-vector space
`Hom_G(V, W)` is Zariski-open (defined by `det ≠ 0`), so if `V ⊗_k K ≃ W ⊗_k K` as
`K[G]`-representations then `V ≃ W` already as `k[G]`-representations. In particular, up to
isomorphism there is at most one `k`-form of a given `K`-representation.

Conventions: an `n`-dimensional `k`-representation of a group `G` is modeled as a monoid
homomorphism `ρ : G →* Matrix (Fin n) (Fin n) k`, and its scalar extension to `K` is
`g ↦ (ρ g).map (algebraMap k K)`. An isomorphism of representations is a matrix `P` with
`IsUnit P.det` intertwining the two actions.

Credit: @yhay81

Not stated: the existence criterion (Brauer obstruction) for descending a C-representation to Q,
or the classification of Q-irreducible representations that split into multiple C-irreducibles.
-/

namespace OMA.S_mo_196022

theorem main :
    ∀ (k K G : Type) [Field k] [Infinite k] [Field K] [Algebra k K] [Group G]
      (n : ℕ) (ρ₁ ρ₂ : G →* Matrix (Fin n) (Fin n) k),
      (∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧
        ∀ g : G, P * (ρ₁ g).map (algebraMap k K) = (ρ₂ g).map (algebraMap k K) * P) →
      (∃ Q : Matrix (Fin n) (Fin n) k, IsUnit Q.det ∧
        ∀ g : G, Q * ρ₁ g = ρ₂ g * Q) := by
  sorry

end OMA.S_mo_196022
