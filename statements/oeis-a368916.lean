import Mathlib

/-!
# The asymptotic mean of A368916

Source: https://oeis.org/A368916
Credit: @romechenko

A276086 sends each digit in the primorial expansion to the exponent of the
corresponding prime. The conditional answer given in A368916 is stated below.
We read the valuation hypothesis in that same enumeration, conditioned on
the prime not dividing A276086(n), as in the related example A369653.
The tail probability for valuation at least k in the uniform natural-number
distribution is 1 / p^k.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_oeis_a368916

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def primorial (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.range i, primeAt j

noncomputable def primeBaseExp (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n.log2 + 1), primeAt i ^ ((n / primorial i) % primeAt i)

def arithmeticDerivative (m : ℕ) : ℕ :=
  ∑ p ∈ m.factorization.support, m.factorization p * (m / p)

noncomputable def conditionalFrequency (p k N : ℕ) : ℝ := by
  classical
  let coprimeIndices := (Finset.range N).filter fun n => ¬ p ∣ primeBaseExp n
  exact (((coprimeIndices.filter fun n => p ^ k ∣
    arithmeticDerivative (primeBaseExp n)).card : ℝ) / (coprimeIndices.card : ℝ))

def valuationHypothesis : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ),
    Tendsto (conditionalFrequency p k) atTop (𝓝 (1 / (p : ℝ) ^ k))

noncomputable def mean (N : ℕ) : ℝ := by
  classical
  exact ((Finset.range N).filter (fun n =>
    ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ arithmeticDerivative (primeBaseExp n))).card / (N : ℝ)

theorem main :
    valuationHypothesis →
      Tendsto mean atTop
        (𝓝 (tprod (fun p : {q : ℕ // q.Prime} => 1 - 1 / (p.val : ℝ) ^ (1 + p.val)))) := by
  sorry

end OMA.S_oeis_a368916
