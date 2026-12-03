import Mathlib

/-!
# The coefficient formula for atomic polynomials

Cedric Lecouvey and Cristian Lenart, *Atomic decomposition of characters and
crystals*, Proposition 2.2.
https://arxiv.org/abs/1809.01262

The finite index set is the dominant-weight order ideal below the highest
weight. The exponent `height μ ν` represents the pairing of `μ - ν` with
the half-sum of positive coroots for comparable weights. The defining atomic
expansion is an identity in the free module on these weights over ℤ[t].
-/

namespace OMA.S_arxiv_1809_01262

open scoped BigOperators

noncomputable def layer {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] [DecidableEq P]
    (height : P → P → ℕ) (μ : P) : P →₀ Polynomial ℤ :=
  ∑ ν ∈ Finset.univ.filter (fun ν => ν ≤ μ),
    Finsupp.single ν (Polynomial.X ^ height μ ν)

theorem main : ∀ {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] [DecidableEq P]
    (height : P → P → ℕ) (K A : P → Polynomial ℤ),
    (∑ ν, Finsupp.single ν (K ν)) = (∑ μ, A μ • layer height μ) →
    ∀ ν : P,
    K ν = ∑ μ ∈ Finset.univ.filter (fun μ => ν ≤ μ),
      Polynomial.X ^ height μ ν * A μ := by
  sorry

end OMA.S_arxiv_1809_01262
