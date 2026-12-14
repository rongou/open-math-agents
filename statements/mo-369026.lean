import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Finite.Basic

/-!
# Lexicographic product L ×ₗ ℤ is a discrete linear order without endpoints whose finite-distance classes recover L

Source: https://mathoverflow.net/questions/369026 (comments on the question).

In discussing models of `Th(ℤ, <)` (discrete linear orders without endpoints, of the form `ℤ · A`,
represented as the lexicographic product `A ×ₗ ℤ`), the comments note that `A` is recovered from
`ℤ · A` as the quotient by the finite-distance relation (two elements have finitely many elements
between them).

This formalization states that for any linear order `L`:
1. Every element `u : L ×ₗ ℤ` has an immediate successor (`∃ s, u < s ∧ ∀ w, u < w → s ≤ w`)
   and an immediate predecessor (`∃ p, p < u ∧ ∀ w, w < u → w ≤ p`).
2. For any `u, v : L ×ₗ ℤ`, the closed interval `Set.Icc (min u v) (max u v)` is finite if and
   only if `(ofLex u).1 = (ofLex v).1`.

Credit: @yhay81

Not stated here: the main question on whether `SecTh(T)` or `SecTh_0(T)` is cofinal in the Turing
degrees, and second-order definability of the finite-distance relation.
-/

namespace OMA.S_mo_369026

/-- For any linear order `L`, `L ×ₗ ℤ` is a discrete linear order without endpoints, and two
elements lie at finite interval distance if and only if they have the same `L`-coordinate. -/
theorem main :
    ∀ {L : Type} [LinearOrder L],
      (∀ u : L ×ₗ ℤ, (∃ s : L ×ₗ ℤ, u < s ∧ ∀ w : L ×ₗ ℤ, u < w → s ≤ w) ∧
        (∃ p : L ×ₗ ℤ, p < u ∧ ∀ w : L ×ₗ ℤ, w < u → w ≤ p)) ∧
      (∀ u v : L ×ₗ ℤ,
        (Set.Icc (min u v) (max u v)).Finite ↔ (ofLex u).1 = (ofLex v).1) := by
  sorry

end OMA.S_mo_369026
