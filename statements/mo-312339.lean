import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Fundamental identities and gauge transformations of curved differential graded algebras

Source: https://mathoverflow.net/questions/312339 (question body: the definition of a curved
differential graded algebra `(B, d, c)` with `d(c) = 0` and `d²(b) = [c, b]`).

Conventions: we model a `ℤ/2`-graded associative ring as an associative ring `B` equipped with
a grading sign involution `σ : B →+* B` (`∀ x, σ (σ x) = x`). An odd derivation `d : B →+ B`
satisfies `σ (d x) = -d (σ x)` and `d (a * b) = d a * b + σ a * d b`. A curvature element
`c : B` is even (`σ c = c`), closed (`d c = 0`), and satisfies `d (d b) = c * b - b * c`.
We state:
1. `d²` is an even derivation of `B`: `d (d (a * b)) = d (d a) * b + a * d (d b)`;
2. `d` commutes with `[c, ·]`: `d (c * b - b * c) = c * d b - d b * c`;
3. for any odd element `α : B` (`σ α = -α`), the gauge-transformed differential
   `d' b = d b + α * b - σ b * α` and shifted curvature `c' = c + d α + α * α` again form a
   curved differential graded algebra (`d'` is an odd `σ`-derivation, `c'` is even, `d' c' = 0`,
   and `d' (d' b) = c' * b - b * c'`).

Credit: @yhay81

Not stated here: the Koszul duality equivalence between QLC algebras and curved dg-algebras
and the coderived category of cdg-modules.
-/

namespace OMA.S_mo_312339

/-- Fundamental derivation and gauge-transformation identities for curved differential graded
algebras modeled via a grading sign involution `σ : B →+* B`. -/
theorem main :
    ∀ (B : Type) [Ring B] (σ : B →+* B) (d : B →+ B) (c : B),
      (∀ x : B, σ (σ x) = x) →
      (∀ x : B, σ (d x) = -d (σ x)) →
      (∀ a b : B, d (a * b) = d a * b + σ a * d b) →
      σ c = c →
      d c = 0 →
      (∀ b : B, d (d b) = c * b - b * c) →
      (∀ a b : B, d (d (a * b)) = d (d a) * b + a * d (d b)) ∧
      (∀ b : B, d (c * b - b * c) = c * d b - d b * c) ∧
      (∀ α : B, σ α = -α →
        let d' : B → B := fun b => d b + α * b - σ b * α
        let c' : B := c + d α + α * α
        (∀ x : B, σ (d' x) = -d' (σ x)) ∧
        (∀ a b : B, d' (a * b) = d' a * b + σ a * d' b) ∧
        σ c' = c' ∧
        d' c' = 0 ∧
        (∀ b : B, d' (d' b) = c' * b - b * c')) := by
  sorry

end OMA.S_mo_312339
