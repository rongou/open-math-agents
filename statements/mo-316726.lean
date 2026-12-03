import Mathlib

/-!
Source: https://mathoverflow.net/questions/316726
Formalization: AI-generated with Codex, submitted by @Genbox.

For the two-arrow Kronecker quiver with one-dimensional vector spaces at both vertices, take arrow scalars (1, λ). The displayed equations show that these representations are pairwise nonisomorphic for distinct λ and that their only idempotent endomorphisms are 0 and 1. The theorem formalizes the scalar intertwining conditions, not quiver representations or module length.
-/
namespace OMA.S_mo_316726

theorem main :
    (∀ l m : ℂ, (∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ v = u ∧ v * l = m * u) ↔ l = m) ∧
    (∀ l u v : ℂ, v = u → v * l = l * u → u ^ 2 = u → v ^ 2 = v →
      (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1)) := by sorry

end OMA.S_mo_316726