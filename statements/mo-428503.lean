import Mathlib

namespace OMA.S_mo_428503

/-- A permutation of `Fin n` is a full `n`-cycle if its powers act transitively on `Fin n`. -/
def IsFullCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, ∃ k : ℕ, (σ ^ k) x = y

/-- Characterization of monotonic 2-tuples of transpositions `(a, b)(c, d)` with `a < b`, `c < d`,
and `b < d` whose product with the standard `n`-cycle `finRotate n` remains a full `n`-cycle:
precisely those with `a < c ≤ b` (crossing or adjacent chords). -/
theorem main :
    ∀ (n : ℕ) (a b c d : Fin n),
      a < b → c < d → b < d →
      (IsFullCycle (finRotate n * Equiv.swap a b * Equiv.swap c d) ↔ a < c ∧ c ≤ b) := by
  sorry

end OMA.S_mo_428503
