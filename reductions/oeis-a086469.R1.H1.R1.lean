import OMAReductions.R_oeis_a086469_R1
import Mathlib

-- Reduction oeis-a086469.R1.H1.R1 of step oeis-a086469.R1.H1
-- Credit: @PetrouilFan

/-!
# Three-prime-factor refinement of the repeated-smallest-prime step

The step asks: if `1 < n`, the smallest prime factor occurs exactly once, and
two distinct primes have squares dividing `n`, then `psigma n ≠ 2 * n`.

The refinement adds the strictly weaker-looking but separable requirement that
`n` has at least three distinct prime factors. This is a genuine strengthening
of the hypothesis: the upstream-proved lemma `Murthy.single_three` derives
`3 ≤ n.primeFactors.card` from exactly the three premises of the step, so the
glue transfers any counterexample of the step to one satisfying the refined
premise. `H1` does not restate the step (it carries an extra premise) and does
not depend on an answer; `H2` is the upstream-proved refinement lemma.
-/

namespace OMA.R_oeis_a086469_R1_H1_R1

open Finset
open scoped Classical BigOperators
open OMA.S_oeis_a086469

/-- Open core: the step with the extra three-prime-factor hypothesis. -/
def H1 : Prop := ∀ n : ℕ, (∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n →
      let full := (m.divisors.image primeSignature).filter (fun s => s.card = m.primeFactors.card)
      let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
      m * (psigma m / (2*m-G)) = n) → 1 < n → n.factorization n.minFac = 1 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) →
    3 ≤ n.primeFactors.card →
    psigma n ≠ 2*n

/-- Upstream-proved bridge: the step's three premises force three distinct
prime factors (`Murthy.single_three`, parent R1.lean:762). -/
def H2 : Prop := ∀ {n : ℕ}, 1 < n → n.factorization n.minFac = 1 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) →
    3 ≤ n.primeFactors.card

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1.H1 := by
  intro hOpen hBridge n hforall hn hs hBoth
  exact hOpen n hforall hn hs hBoth (hBridge hn hs hBoth)

end OMA.R_oeis_a086469_R1_H1_R1
