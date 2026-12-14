import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotient of an abelian group by n-th powers: exponent and universal property

Source: https://mathoverflow.net/questions/484263 (question body).

The question considers the `p`-Selmer group `K(S, p)` inside `Kˣ / (Kˣ)^p` (the multiplicative
group of nonzero elements of a number field modulo `p`-th powers), noting that it is killed by
`p` (so it is an `𝔽_p`-vector space). Here we formalize the general group-theoretic construction
for any commutative group `G` and `n : ℕ`:
1. Every element `y` of the quotient `G ⧸ (powMonoidHom n : G →* G).range` satisfies `y ^ n = 1`.
2. Universal property: every homomorphism `φ : G →* H` into a group `H` with `∀ h : H, h ^ n = 1`
   factors uniquely through `G ⧸ (powMonoidHom n).range`.
3. Any homomorphism `N : G →* K` induces a well-defined homomorphism between the quotients
   `G ⧸ (powMonoidHom n).range →* K ⧸ (powMonoidHom n).range` (as in the norm subgroup `Z`).

Credit: @yhay81

Not stated here: number fields, places `S`, valuations, the `p`-Selmer group `K(S, p)`,
finiteness of its `𝔽_p`-dimension, and algorithms for expressing an element in terms of a
spanning set.
-/

namespace OMA.S_mo_484263

/-- For any commutative group `G` and `n : ℕ`, the quotient `G ⧸ (powMonoidHom n).range` has
exponent dividing `n`, satisfies the universal property for homomorphisms into groups of exponent
dividing `n`, and is functorial in `G`. -/
theorem main :
    ∀ {G : Type*} [CommGroup G] (n : ℕ),
      (∀ y : G ⧸ (powMonoidHom n : G →* G).range, y ^ n = 1) ∧
      (∀ {H : Type*} [Group H] (φ : G →* H), (∀ h : H, h ^ n = 1) →
        ∃! ψ : (G ⧸ (powMonoidHom n : G →* G).range) →* H,
          ∀ g : G, ψ (g : G ⧸ (powMonoidHom n : G →* G).range) = φ g) ∧
      (∀ {K : Type*} [CommGroup K] (N : G →* K),
        ∃ N' : (G ⧸ (powMonoidHom n : G →* G).range) →* (K ⧸ (powMonoidHom n : K →* K).range),
          ∀ g : G, N' (g : G ⧸ (powMonoidHom n : G →* G).range) =
            (N g : K ⧸ (powMonoidHom n : K →* K).range)) := by
  sorry

end OMA.S_mo_484263
