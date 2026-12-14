import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Generating random smooth numbers (or, What do random smooth numbers look like?)

Source: https://mathoverflow.net/questions/40439

For every positive bit length, written as `k + 1`, and every smoothness bound `S`,
the sample space consists of the integers in `[2^k, 2^(k+1))` all of whose prime
divisors are at most `S`. Using an integer cutoff loses no generality because
prime divisors are integers. A zero bit length has no positive integers.

Draw independent geometric exponents for the primes up to `S`, with
continuation probability `p^(-α)` for any positive tilt `α`. Cap each exponent
at the bit length. Multiply the known prime powers, discard products outside the
bit interval, and accept a product `n` in the interval with probability
`(n / 2^(k+1))^α`. Repeat independent trials until acceptance when the
sample space is nonempty. The one-trial law gives the exact success rate and
the conditional law on acceptance is uniform. For sparse implementation, on
each dyadic block starting at `2^j` one can generate Bernoulli marks of rate
`(2^j)^(-α)` by geometric skips, then test primality at the marked integers
and thin the prime marks to rate `p^(-α)`. A surviving mark is the first
success for that prime's geometric exponent. This avoids trial division of
the products and does not require visiting every prime. The gap and thinning
identities certify that the sparse procedure has the specified proposal law.
For a nonempty prime set, the success rate is maximized at the tilt satisfying
`Σ log(p)/(p^α - 1) = log(2^(k+1))`, obtained by differentiating its logarithm.
The tilt can be approximated for efficiency because exact uniformity holds at
every positive tilt.

For the distribution questions, select any finite set `Q` of allowed primes.
At a prescribed vector of valuations, remove the product of the specified
prime powers. The remaining factor is supported on the allowed primes outside
`Q`, and its interval is rescaled by that product. The law sums these
cofactor counts over all valuation vectors satisfying a specified event. For
a prime interval take `Q` to be its allowed primes. Counting positive
coordinates gives the law for distinct prime factors, and summing coordinates
gives the law with multiplicity. For a single prime take a singleton `Q`.
Primes above the smoothness bound have valuation zero.
-/

namespace OMA.S_mo_40439

open scoped BigOperators

def upper (k : ℕ) : ℕ := 2 ^ (k + 1)

def targets (k S : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (upper k)).filter (· ∈ Nat.factoredNumbers (Nat.primesLE S))

abbrev PrimeUpTo (S : ℕ) := ↥(Nat.primesLE S)

def primeProduct (Q : Finset ℕ) (a : Q → ℕ) : ℕ := ∏ p : Q, p.val ^ a p

def sampleValue (k S : ℕ) (e : PrimeUpTo S → Fin (k + 2)) : ℕ :=
  primeProduct (Nat.primesLE S) (fun p ↦ (e p).val)

noncomputable def geometricWeight (b : ℕ) (r : ℝ) (e : Fin (b + 1)) : ℝ :=
  r ^ e.val * (if e.val < b then 1 - r else 1)

/-- Probability of a prescribed mark path with pending failures after the last gap. -/
noncomputable def markPathWeight (q : ℝ) : ℕ → List Bool → ℝ
  | failures, [] => (1 - q) ^ failures
  | failures, false :: marks => markPathWeight q (failures + 1) marks
  | failures, true :: marks => ((1 - q) ^ failures * q) * markPathWeight q 0 marks

/-- First mark at rate `q`, thin to rate `r`, then draw the remaining exponent. -/
noncomputable def thinnedWeight (b : ℕ) (q r : ℝ) (e : Fin (b + 2)) : ℝ :=
  Fin.cases ((1 - q) + q * (1 - r / q))
    (fun j ↦ (q * (r / q)) * geometricWeight b r j) e

noncomputable def continuation (α : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-α)

noncomputable def proposal (k S : ℕ) (α : ℝ) (e : PrimeUpTo S → Fin (k + 2)) : ℝ :=
  ∏ p : PrimeUpTo S, geometricWeight (k + 1) (continuation α p.val) (e p)

noncomputable def trialWeight (k S : ℕ) (α : ℝ) (e : PrimeUpTo S → Fin (k + 2)) : ℝ :=
  if 2 ^ k ≤ sampleValue k S e ∧ sampleValue k S e < upper k then
    proposal k S α e * ((sampleValue k S e : ℝ) / upper k) ^ α
  else 0

noncomputable def unitWeight (k S : ℕ) (α : ℝ) : ℝ :=
  (∏ p : PrimeUpTo S, (1 - continuation α p.val)) * (upper k : ℝ) ^ (-α)

open scoped Classical in
noncomputable def eventWeight (k S : ℕ) (α : ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ e : PrimeUpTo S → Fin (k + 2), if E (sampleValue k S e) then trialWeight k S α e else 0

def cofactorCount (k S : ℕ) (Q : Finset ℕ) (a : Q → Fin (k + 1)) : ℕ :=
  let d := primeProduct Q (fun p ↦ (a p).val)
  ((Finset.Ico 1 (upper k)).filter fun m ↦
    m ∈ Nat.factoredNumbers (Nat.primesLE S \ Q) ∧ 2 ^ k ≤ d * m ∧ d * m < upper k).card

open scoped Classical in
theorem main :
    (∀ (q : ℝ) (marks : List Bool),
      markPathWeight q 0 marks = (marks.map (fun mark ↦ if mark then q else 1 - q)).prod) ∧
    (∀ (b : ℕ) (q r : ℝ), 0 < q → q ≤ 1 → 0 ≤ r → r ≤ q → ∀ e,
      thinnedWeight b q r e = geometricWeight (b + 1) r e) ∧
    ∀ (k S : ℕ) (α : ℝ), 0 < α →
    (∀ e, 0 ≤ trialWeight k S α e ∧ trialWeight k S α e ≤ proposal k S α e) ∧
    (∑ e, proposal k S α e) = 1 ∧
    0 < unitWeight k S α ∧
    (∀ E : ℕ → Prop,
      eventWeight k S α E = ((targets k S).filter E).card * unitWeight k S α) ∧
    (eventWeight k S α (fun _ ↦ True) ≤ 1) ∧
    (0 < eventWeight k S α (fun _ ↦ True) ↔ (targets k S).Nonempty) ∧
    (∀ n ∈ targets k S, ∀ p, p.Prime → S < p → n.factorization p = 0) ∧
    ((targets k S).Nonempty →
      (∀ E : ℕ → Prop,
        eventWeight k S α E / eventWeight k S α (fun _ ↦ True) =
          (((targets k S).filter E).card : ℝ) / (targets k S).card) ∧
      (∀ (Q : Finset ℕ), Q ⊆ Nat.primesLE S → ∀ F : (Q → ℕ) → Prop,
        eventWeight k S α (fun n ↦ F (fun p ↦ n.factorization p.val)) /
            eventWeight k S α (fun _ ↦ True) =
          (∑ a : Q → Fin (k + 1), if F (fun p ↦ (a p).val) then (cofactorCount k S Q a : ℝ) else 0) /
            (targets k S).card)) := by
  sorry

end OMA.S_mo_40439
