import Mathlib

/-!
# Three distinct primes summing to a prime cube

Source: https://oeis.org/A289193
Reference: I. M. Vinogradov, Representation of an odd number as a sum of three primes (1937).

A289193 counts unordered representations. Increasing triples count
each representation exactly once. The term for the prime 2 vanishes,
and Vinogradov's quantitative three-primes theorem gives the order
of growth. Triples with a repeated prime contribute only O(m) for
sum m, and the remaining ordered triples are counted six times.
-/

namespace OMA.S_oeis_a289193

def tripleCount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).filter
    (fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m)).card

theorem main :
    tripleCount (2 ^ 3) = 0 ∧ tripleCount (3 ^ 3) = 3 ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      let scale := (p : ℝ) ^ 6 / (Real.log (p : ℝ)) ^ 3
      c * scale ≤ (tripleCount (p ^ 3) : ℝ) ∧ (tripleCount (p ^ 3) : ℝ) ≤ C * scale := by
  sorry

end OMA.S_oeis_a289193
