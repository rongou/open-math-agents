import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Discrete reflection principle for 1D simple random walks

Source: https://mathoverflow.net/questions/294647 (question body).

The question asks about the historical origin of the reflection principle for simple random walks
and Brownian motion. We formalize the discrete reflection principle for `n`-step `±1` simple random
walks starting at `0`: for integers `0 < k` and `m < k`, the number of walks `s : Fin n → Bool`
that hit height `k` at some time `t ≤ n` and end at height `m` equals the number of walks of
length `n` that end at height `2 * k - m`.

Conventions: each step `b : Bool` contributes `stepVal b = if b then 1 else -1 : ℤ`, the position
after `t` steps is `walkPos s t = ∑ i : Fin n, if i.val < t then stepVal (s i) else 0`, and
counts of subtypes are expressed via `Nat.card`.

Credit: @yhay81

Not stated here: historical attribution (Désiré André vs. Mirimanoff/Feller) and the continuous
reflection principle for Brownian motion.
-/

namespace OMA.S_mo_294647

/-- Signed `±1` step corresponding to a boolean step. -/
def stepVal (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Position of the 1D simple random walk `s` after `t` steps. -/
def walkPos {n : ℕ} (s : Fin n → Bool) (t : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < t then stepVal (s i) else 0

/-- Whether the walk `s` reaches height `k` at some time `t ≤ n`. -/
def hits {n : ℕ} (s : Fin n → Bool) (k : ℤ) : Prop :=
  ∃ t ≤ n, walkPos s t = k

theorem main :
    ∀ (n : ℕ) (k m : ℤ), 0 < k → m < k →
      Nat.card {s : Fin n → Bool // hits s k ∧ walkPos s n = m} =
      Nat.card {s : Fin n → Bool // walkPos s n = 2 * k - m} := by
  sorry

end OMA.S_mo_294647
