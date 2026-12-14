import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4
import Mathlib

-- Reduction Erdos931.erdos_931.variants.exists_prime.R4.H1.R1 of step Erdos931.erdos_931.variants.exists_prime.R4.H1
-- Credit: @MBimrose
-- Builds on reductions/Erdos931.erdos_931.variants.exists_prime.R3.lean (lefttosolve main): the same
-- block-product language and prime-support hypothesis as the cited R3 reduction, which splits the
-- original statement by the size of `n₁`; this reduction splits the equal-length step by the size
-- of the window `[n, m+k]` (short `m + k ≤ 2n` vs long `2n < m + k`), a different dichotomy of a
-- different statement.

/-!
# Erdős 931, equal-length case: split by the size of the window

The parent step (the equal-length case of one accepted reduction of Erdős 931) is

  if `3 ≤ k`, `n + k ≤ m`, and the two blocks `n+1, …, n+k` and `m+1, …, m+k` have the **same**
  prime divisors larger than `k`, then some prime lies in `[n, m]`.

The natural and exhaustive dichotomy is the size of the window `[n, m+k]` measured against `n`:

* `H1` — the **short window** `m + k ≤ 2n`.  Here the gap `(n, m]` and the two blocks all live
  below `2n`, so the prime `p ∈ [n, m]` one is looking for cannot be produced by a bound on the
  next prime: it must come from the arithmetic of the two equal blocks, i.e. from the interaction
  of the support equality with the short window.  This is where the whole difficulty of the parent
  step sits.
* `H2` — the **long window** `2n < m + k`.  Here Bertrand's postulate produces a prime in `(n, 2n]`
  and the window is long enough that the support argument pushes it into `[n, m]`; this half is
  the tractable one.

Each hypothesis is the parent step with **one extra hypothesis**, hence strictly weaker than it,
and together they cover every instance of the parent step.  `main` is FULLY PROVED: it is the
single case split on `m + k ≤ 2n` and applies `H1` or `H2` accordingly, using nothing else.

The two halves are not a relabelling of the parent step: `H1` is a statement about a strictly
smaller set of instances (short windows), while `H2` is the disjoint long-window case and is
Bertrand-provable.  Thus `H1` together with the Bertrand argument for `H2` suffices for the
parent step.
-/

open Finset

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1

/-- **Short window** (`m + k ≤ 2n`): the parent step for the case where both blocks and the gap
sit below `2n`, so no prime-gap bound reaches the required prime.  Strictly weaker than the parent
step, since it has the extra hypothesis `m + k ≤ 2 * n`. -/
def H1 : Prop :=
  ∀ k n m : ℕ, 3 ≤ k → n + k ≤ m → m + k ≤ 2 * n →
    (∀ p : ℕ, p.Prime → k < p →
      ((p ∣ ∏ i ∈ Icc 1 k, (n+i)) ↔ (p ∣ ∏ j ∈ Icc 1 k, (m+j)))) →
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ m

/-- **Long window** (`2n < m + k`): the parent step for the case where Bertrand's postulate gives a
prime in `(n, 2n]` and the window is long enough to place it in `[n, m]`.  Strictly weaker than the
parent step, since it has the extra hypothesis `2 * n < m + k`. -/
def H2 : Prop :=
  ∀ k n m : ℕ, 3 ≤ k → n + k ≤ m → 2 * n < m + k →
    (∀ p : ℕ, p.Prime → k < p →
      ((p ∣ ∏ i ∈ Icc 1 k, (n+i)) ↔ (p ∣ ∏ j ∈ Icc 1 k, (m+j)))) →
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ m

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R4.H1 := by
  intro h1 h2 k n m hk hle hsupp
  by_cases hwin : m + k ≤ 2 * n
  · exact h1 k n m hk hle hwin hsupp
  · exact h2 k n m hk hle (by omega) hsupp

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1
