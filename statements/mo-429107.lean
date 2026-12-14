import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.RingTheory.Ideal.Defs

/-!
# Henselization of normal rings (Milne's EC)

Source: https://mathoverflow.net/questions/429107 (question body, third paragraph: the
decomposition group `D = {σ ∈ G | σ(n) = n}` of an ideal `n` and its fixed subring
`B^D = {b ∈ B | ∀ σ ∈ D, σ(b) = b}`).
Credit: @yhay81

For a group `G` acting by ring automorphisms on a commutative ring `B` (`[MulSemiringAction G B]`)
and an ideal `n : Ideal B`, we state that:
1. The decomposition set `{σ : G | ∀ b : B, σ • b ∈ n ↔ b ∈ n}` (equivalently `σ(n) = n`) is
   the carrier of a subgroup `D : Subgroup G`.
2. The fixed-point set `{b : B | ∀ σ ∈ D, σ • b = b}` is the carrier of a subring `S : Subring B`.

Not stated here: Milne's construction of the Henselization `A^h` as the localization of `B^D` at
`n^D` and the main question comparing it with the direct limit of étale neighborhoods.
-/

namespace OMA.S_mo_429107

theorem main :
    ∀ (G B : Type) [Group G] [CommRing B] [MulSemiringAction G B] (n : Ideal B),
      ∃ (D : Subgroup G) (S : Subring B),
        (∀ σ : G, σ ∈ D ↔ ∀ b : B, σ • b ∈ n ↔ b ∈ n) ∧
        (∀ b : B, b ∈ S ↔ ∀ σ ∈ D, σ • b = b) := by
  sorry

end OMA.S_mo_429107
