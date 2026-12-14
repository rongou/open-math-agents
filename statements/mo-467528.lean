import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Isotropy Lower Bound for Equivariant Projective Embeddings (MO 467528)

Suppose a group `G` acts on projective space `ℙᵐ(K)` via a diagonalizable
linear representation `g · [z₀ : ... : zₘ] = [χ₀(g) z₀ : ... : χₘ(g) zₘ]`
(as holds for every finite-order projective linear transformation over `ℂ`).
Then the projective isotropy (stabilizer) subgroup
`Stab_G([z]) = {g ∈ G | ∃ c ∈ Kˣ, ∀ i, χᵢ(g) * zᵢ = c * zᵢ}`
depends only on the nonempty support `{i ∈ Fin (m + 1) | zᵢ ≠ 0}`.
Consequently:
1. At most `2^(m + 1) - 1` (hence `< 2^(m + 1)`) distinct subsets of `G` occur
   as projective isotropy subgroups on `ℙᵐ(K)`.
2. If an equivariant embedding `ι : X → ℙᵐ(K)` realizes a finite family `S` of
   distinct isotropy subgroups of `G`, then `S.card < 2 ^ (m + 1)` (giving the
   lower bound `m ≥ log₂(|S|) - 1` on the ambient projective dimension).

Credit: @yhay81
-/

namespace OMA.S_mo_467528

/-- Projective isotropy set of a nonzero vector `z : Fin (m + 1) → K` under a
diagonal linear action `χ : Fin (m + 1) → G → K`. -/
def projStab {G K : Type} [Field K] {m : ℕ}
    (χ : Fin (m + 1) → G → K) (z : Fin (m + 1) → K) : Set G :=
  { g : G | ∃ c : K, c ≠ 0 ∧ ∀ i : Fin (m + 1), χ i g * z i = c * z i }

/--
For any group/type `G`, field `K`, dimension `m : ℕ`, and diagonal action
`χ : Fin (m + 1) → G → K`:
1. Two vectors with the same support `{i | z i ≠ 0}` have the exact same
   projective isotropy set `projStab χ z`.
2. Any finite collection `S` of projective isotropy sets of nonzero vectors in
   `K^(m + 1)` has cardinality `S.card ≤ 2 ^ (m + 1) - 1` (and hence
   `S.card < 2 ^ (m + 1)`).
-/
theorem main :
    ∀ (G K : Type) [Field K] (m : ℕ) (χ : Fin (m + 1) → G → K),
      (∀ z₁ z₂ : Fin (m + 1) → K,
        (∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) →
        projStab χ z₁ = projStab χ z₂) ∧
      (∀ (S : Finset (Set G)),
        (∀ H ∈ S, ∃ z : Fin (m + 1) → K, z ≠ 0 ∧ H = projStab χ z) →
        S.card ≤ 2 ^ (m + 1) - 1 ∧ S.card < 2 ^ (m + 1)) := by
  sorry

end OMA.S_mo_467528
