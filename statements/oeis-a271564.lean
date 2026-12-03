import Mathlib

/-!
# OEIS A271564

Source: https://oeis.org/A271564
Credit: @Draconna

For a prime cutoff, count the starting residues of gaps of length six
in the cyclic reduced residue system modulo its primorial. The endpoints
are units and the five intermediate residues are nonunits. Using a prime
cutoff is equivalent to indexing by the first, second, and subsequent
primes in the entry.

The product formula is given in the OEIS entry and independently in
Steven Brown, arXiv:2311.06873, equation (18). The empty products give
zero at the cutoffs 2 and 3, as in the entry.
-/

namespace OMA.S_oeis_a271564

open scoped BigOperators

/-- Primes at most the cutoff. -/
def primesThrough (cutoff : ℕ) : Finset ℕ :=
  (Finset.range (cutoff + 1)).filter Nat.Prime

/-- The primorial associated with a prime cutoff. -/
def primorial (cutoff : ℕ) : ℕ :=
  ∏ p ∈ primesThrough cutoff, p

/-- The primes occurring in the two products in the formula. -/
def largerPrimes (cutoff : ℕ) : Finset ℕ :=
  (primesThrough cutoff).filter (fun p => 3 < p)

/-- A gap of six in the cyclic ordering of unit residues. -/
def IsGapStart {m : ℕ} (x : ZMod m) : Prop :=
  IsUnit x ∧ IsUnit (x + 6) ∧
    ∀ j ∈ Finset.Icc (1 : ℕ) 5, ¬ IsUnit (x + (j : ZMod m))

theorem main : ∀ cutoff : ℕ, cutoff.Prime →
    Nat.card {x : ZMod (primorial cutoff) // IsGapStart x} =
      2 * (∏ p ∈ largerPrimes cutoff, (p - 2)) -
        2 * (∏ p ∈ largerPrimes cutoff, (p - 3)) := by
  sorry

end OMA.S_oeis_a271564
