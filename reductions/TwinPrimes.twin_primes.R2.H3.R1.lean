import OMAReductions.R_TwinPrimes_twin_primes_R2

-- Credit: @Oceanswave

/-!
# Twin Prime Conjecture: Exact Collapse of the Nested Liouville-Kuhn Parity Sum

In `TwinPrimes.twin_primes.R2.H3`, the parity-breaking bound sums over rough shifted primes
`p + 2` an inner map over prime divisors `q` of `p + 2` satisfying `q ^ 5 ≤ p ^ 2`:
`((-1)^Ω(p+2) + (1/2) * ∑_{q | p+2, q^5 ≤ p^2} (-1)^Ω((p+2)/q)) / 2`.

By complete multiplicativity of the prime-factor count (`Ω((p + 2) / q) + 1 = Ω(p + 2)`),
every term in the inner sum equals `-λ(p + 2)`, where `λ = ArithmeticFunction.liouville` is
the Liouville function. The entire nested sum collapses identically to the single-layer
Liouville-weighted sum with weight `(2 - k(p)) / 4`, where `k(p)` is the number of prime
factors (with multiplicity) of `p + 2` satisfying `q ^ 5 ≤ p ^ 2`. We also discretize the
positive margin `δ` to `1 / m` (`0 < m`) and unpack `∃ᶠ X in Filter.atTop` into `∀ N, ∃ X ≥ N`.

* `H1`: Pointwise/sum collapse identity relating the nested divisor-quotient sum to the
  single-layer Liouville sum for every `X : ℕ`.
* `H2`: Discrete-margin (`1 / m`) Liouville-Kuhn cancellation bound for arbitrarily large `X`.
-/

namespace OMA.R_TwinPrimes_twin_primes_R2_H3_R1

/-- Exact collapse of the nested prime-quotient parity sum into a single-layer Liouville sum. -/
def H1 : Prop :=
  ∀ X : ℕ,
    let S := (Finset.Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      ((1 / 2 : ℝ) * ((-1 : ℝ) ^ (p + 2).primeFactorsList.length +
        (1 / 2 : ℝ) * (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).map
          (fun q => (-1 : ℝ) ^ ((p + 2) / q).primeFactorsList.length)).sum))) =
    ∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      (((2 - (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)) / 4) *
        ((ArithmeticFunction.liouville (p + 2) : ℤ) : ℝ))

/-- Single-layer Liouville-Kuhn cancellation bound with discrete margin `1 / m` for arbitrarily
large `X`. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let S := (Finset.Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      (((2 - (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)) / 4) *
        ((ArithmeticFunction.liouville (p + 2) : ℤ) : ℝ))) ≤
      (2 / 5 - 1 / (m : ℝ)) * Real.log (Real.log (X : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2.H3 := by
  intro h1 h2
  obtain ⟨m, hm, hX⟩ := h2
  refine ⟨1 / (m : ℝ), div_pos one_pos (Nat.cast_pos.mpr hm), Filter.frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨X, hNX, hle⟩ := hX N
  refine ⟨X, hNX, ?_⟩
  have hXeq := h1 X
  dsimp only at hXeq hle ⊢
  rw [hXeq]
  exact hle

end OMA.R_TwinPrimes_twin_primes_R2_H3_R1
