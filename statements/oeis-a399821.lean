import Mathlib

/-!
# A399821: admissible tuples and prime clusters

Source: https://oeis.org/A399821
Credit: @MechaVanguard

An `admissible` tuple of offsets misses at least one residue class modulo every prime, which is
what the Hardy-Littlewood prime-tuples heuristic requires. `A399821(n)` is the maximum number of
elements of an admissible tuple whose consecutive gaps are at most `2 * n`.

The OEIS entry records the prediction that, for every `n`, infinitely many clusters of primes
with consecutive gaps at most `2 * n` attain that maximum size.  The statement below avoids
naming `A399821(n)` by quantifying over the maximal tuples: for any admissible `T` (normalised by
`0 ∈ T`) with gaps at most `2 * n` and of maximal size, there are infinitely many prime clusters
with the same cardinality and the same gap bound.

`Finset ℕ` is used for both tuples and clusters; a tuple is normalised by `0 ∈ T` so that the
gap condition cannot be satisfied by unboundedly many translates.
-/

namespace OMA.S_oeis_a399821

/-- A tuple of offsets misses at least one residue class modulo every prime. -/
def IsAdmissible (T : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (T.image (fun t : ℕ => t % p)).card < p

/-- Every element of `T` that has a larger neighbour in `T` has such a neighbour within `2 * m`. -/
def HasGapsAtMost (m : ℕ) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, (∃ y ∈ T, x < y) → ∃ y ∈ T, x < y ∧ y ≤ x + 2 * m

/-- A cluster of primes with consecutive gaps at most `2 * m`. -/
def IsPrimeCluster (m : ℕ) (C : Finset ℕ) : Prop :=
  (∀ x ∈ C, Nat.Prime x) ∧ HasGapsAtMost m C

theorem main :
    ∀ n : ℕ, ∀ T : Finset ℕ,
      0 ∈ T → IsAdmissible T → HasGapsAtMost n T →
      (∀ T' : Finset ℕ, 0 ∈ T' → IsAdmissible T' → HasGapsAtMost n T' → T'.card ≤ T.card) →
      Set.Infinite {C : Finset ℕ | C.card = T.card ∧ IsPrimeCluster n C} := by
  sorry

end OMA.S_oeis_a399821
