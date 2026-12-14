import OMAStatements.S_oeis_a359868

-- Reduction oeis-a359868.R1 of A359868: a(n) is the smallest prime q such that A305411(n) + q is a square.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A305411 has exactly 103 terms: finite part and open tail

`IsA305411 p` says that `p` is prime and `p + q` is not a square for any prime `q ≤ p`.
Equivalently, `t ^ 2 - p` is not prime for any `t` with `p < t ^ 2 ≤ 2 p`.

* `H1` (finite, provable by kernel computation): for `p ≤ 186481`, `IsA305411 p` holds exactly
  for the 103 listed primes. A sieve confirms exactly these 103 terms below `2 · 10 ^ 6`.
  hkvst (notes #482970 and #494886) has a chunked `decide +kernel` classification of all
  `p < 200000`.
* `H2` (open, Hardy-Littlewood type): no prime `p > 186481` is a term, i.e. each such `p` has a
  prime of the form `t ^ 2 - p` with `p < t ^ 2 ≤ 2 p`.

`main`: the set of terms equals the explicit `Finset`, whose card is `103`.
-/

namespace OMA.R_oeis_a359868_R1

open OMA.S_oeis_a359868

/-- Finite part: the terms up to `186481` are exactly the 103 listed primes. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 186481 → (IsA305411 p ↔ p ∈ ({
    3, 5, 17, 37, 43, 67, 109, 151, 157, 163, 181, 199,
    229, 331, 367, 373, 421, 433, 577, 601, 613, 691, 757, 823,
    919, 997, 1009, 1051, 1093, 1231, 1399, 1429, 1459, 1579, 1669, 1777,
    1789, 1831, 2083, 2179, 2389, 2521, 2731, 3019, 3229, 3301, 3457, 4027,
    4549, 5119, 6301, 6343, 6421, 6451, 7333, 7351, 8221, 8467, 8677, 8719,
    8941, 9769, 10429, 10627, 10831, 11131, 11839, 12583, 12601, 14629, 15661, 17539,
    18199, 18253, 20011, 20749, 20959, 22291, 23209, 23269, 23671, 24061, 25111, 27259,
    28711, 35449, 35461, 37039, 41911, 49009, 51991, 53419, 55339, 57649, 60901, 61471,
    65269, 74761, 103171, 111031, 113989, 135829, 186481} : Finset ℕ))

/-- Open tail: no term exceeds `186481`. -/
def H2 : Prop := ∀ p : ℕ, 186481 < p → ¬ IsA305411 p

/-- If `S` lists the terms up to `186481` and no term is larger, then the terms are exactly `S`. -/
theorem ncard_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ 186481)
    (h1 : ∀ p : ℕ, p ≤ 186481 → (IsA305411 p ↔ p ∈ S)) (h2 : H2) :
    Set.ncard {p : ℕ | IsA305411 p} = S.card := by
  have hset : {p : ℕ | IsA305411 p} = (S : Set ℕ) := by
    ext p
    show IsA305411 p ↔ p ∈ (S : Set ℕ)
    rw [Finset.mem_coe]
    by_cases hp : p ≤ 186481
    · exact h1 p hp
    · constructor
      · intro h
        exact absurd h (h2 p (by omega))
      · intro hmem
        have := hS p hmem
        omega
  rw [hset, Set.ncard_coe_finset]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359868.main := by
  intro h1 h2
  rw [ncard_eq _ (by decide +kernel) h1 h2]
  decide +kernel

end OMA.R_oeis_a359868_R1
