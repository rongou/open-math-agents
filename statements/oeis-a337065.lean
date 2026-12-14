import Mathlib

/-!
# A337065: Infinite sum of the prime numbers, compacted

Source: https://oeis.org/A337065
Credit: @alxy1018-ctrl

The entry is generated greedily. Let `p` be the smallest prime not yet used by any earlier
block. Among the runs of `len ≥ 2` consecutive primes starting at `p`, take the shortest one
whose sum has exactly one representation as a sum of at least two consecutive primes and that
has not occurred as an earlier term. That sum is the next term, and the run's primes are then
used up. The entry conjectures that this construction never stops and that the runs consume
every prime, so that the prime parts of the successive terms are exactly `2, 3, 5, 7, 11, ...`.

The reading of the ambiguous parts follows the COMMENT by R. J. Mathar on the entry, which
describes the terms as the smallest elements of A084146 whose prime parts are disjoint from
the earlier ones and contain the smallest prime not used before.
-/

namespace OMA.S_oeis_a337065

/-- The sum of the `len` consecutive primes starting at the `start`-th prime (`Nat.nth`, so
`start = 0` means the primes `2, 3, ...`). -/
noncomputable def blockSum (start len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, Nat.nth Nat.Prime (start + i)

/-- `n` has exactly one representation as a sum of at least two consecutive primes. -/
def HasUniqueBlockSum (n : ℕ) : Prop :=
  ∃! p : ℕ × ℕ, 2 ≤ p.2 ∧ blockSum p.1 p.2 = n

/-- The length of the shortest run of at least two consecutive primes starting at the
`start`-th prime whose sum is unique and is not in `used`. -/
noncomputable def nextLength (start : ℕ) (used : List ℕ) : ℕ :=
  sInf {len | 2 ≤ len ∧ HasUniqueBlockSum (blockSum start len) ∧ blockSum start len ∉ used}

/-- After `n` blocks: the index of the first prime not yet consumed, and the sums chosen so
far (most recent first). -/
noncomputable def state : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | n + 1 =>
      let (start, used) := state n
      let len := nextLength start used
      (start + len, blockSum start len :: used)

/-- The greedy construction of A337065 never stops: every step takes a run of at least two
primes with a unique new sum, and the runs together consume every prime. -/
theorem main :
    (∀ n : ℕ,
        2 ≤ nextLength (state n).1 (state n).2 ∧
          HasUniqueBlockSum (blockSum (state n).1 (nextLength (state n).1 (state n).2)) ∧
          blockSum (state n).1 (nextLength (state n).1 (state n).2) ∉ (state n).2) ∧
      ∀ i : ℕ, ∃ n : ℕ, (state n).1 ≤ i ∧ i < (state (n + 1)).1 := by
  sorry

end OMA.S_oeis_a337065
