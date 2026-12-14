import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1

-- Reduction GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R1 of step GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Selberg Prime-Factorization Decomposition of the Truncated Goldbach Singular Series

For every cutoff `D` and modulus `N`, expanding `log d = ∑_{p ∣ d} log p` on squarefree
`d ∈ [2, D]` coprime to `N` and re-indexing along `(d, p) ↔ (p, d / p)` factors the signed
logarithmic totient sum into a prime-weighted sum of `log`-free Mobius-totient sums:
`S_odd(D, N) - S_even(D, N) = ∑_{p ≤ D, p ∤ N} (log p / (p - 1)) * ∑_{k ≤ D / p, (k, Np) = 1, sf(k)} (-1)^{Ω(k)} / φ(k)`.
Together with the unconditional cutoff bound `58 ≤ ⌊√((2m) / ⌊√⌊√(2m)⌋⌋)⌋` for `m > 25000`
(`H1`), this reduces the Goldbach truncated singular-series lower bound to `H2`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1

/-- Exact Selberg prime-factorization exchange identity for squarefree logarithmic totient sums
and the explicit lower bound `58 ≤ D` on the Bombieri-Vinogradov-scale cutoff for `m > 25000`. -/
def H1 : Prop :=
  (∀ D N : ℕ,
    (∑ d ∈ (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
    (∑ d ∈ (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d N ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
    ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (N * p) ∧ Squarefree k),
          ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ))) ∧
  (∀ m : ℕ, 25000 < m →
    58 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))

/-- Factored prime-weighted truncated Mobius-totient lower bound exceeding `1` for `m > 25000`
at cutoff `D = ⌊√((2m) / ⌊√⌊√(2m)⌋⌋)⌋ ≥ 58`. -/
def H2 : Prop :=
  ∀ m : ℕ, 25000 < m →
    let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    58 ≤ D →
      (1 : ℝ) <
        ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p (2 * m)),
          (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k),
              ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨hfact, hcut⟩ h2 m hm
  have h58 := hcut m hm
  have hlt := h2 m hm h58
  have heq := hfact (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))) (2 * m)
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1
