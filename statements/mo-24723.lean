import Mathlib

/-!
# Chain of monoids with actions: when is it an iterated semidirect product?
Source: https://mathoverflow.net/questions/24723
The asker has monoids M (i+1) acting on monoids M i by maps satisfying
(m * m') . n = m . (m' . n), 1 . n = n and m . (n * n') = (m . n) * (m . n'),
and asks what structure this is. The axioms do NOT require m . 1 = 1.
Claim: for one level (N acting on M), the semidirect product multiplication
(a, x) * (b, y) = (a * b, x * (a . y)) on N x M is always associative and has (1, 1)
as left identity, and (1, 1) is a two-sided identity exactly when every m . 1 = 1.
So a level is a semidirect product monoid exactly when the action is by monoid
endomorphisms, i.e. N acts through a monoid homomorphism N -> Monoid.End M.
-/

namespace OMA.S_mo_24723

/-- the semidirect product multiplication on pairs -/
def smul' {N M : Type} [Mul N] [Mul M] (act : N → M → M) (p q : N × M) : N × M :=
  (p.1 * q.1, p.2 * act p.1 q.2)

theorem main : ∀ (N M : Type) [Monoid N] [Monoid M] (act : N → M → M),
    (∀ m m' (n : M), act (m * m') n = act m (act m' n)) →
    (∀ n : M, act 1 n = n) →
    (∀ m (n n' : M), act m (n * n') = act m n * act m n') →
    ((∀ p q r : N × M, smul' act (smul' act p q) r = smul' act p (smul' act q r)) ∧
    (∀ p : N × M, smul' act (1, 1) p = p) ∧
    ((∀ p : N × M, smul' act p (1, 1) = p) ↔ ∀ m, act m 1 = 1) ∧
    ((∀ m, act m 1 = 1) ↔ ∃ φ : N →* Monoid.End M, ∀ m n, φ m n = act m n)) := by
  sorry

end OMA.S_mo_24723
