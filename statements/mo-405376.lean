import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries

/-!
# Uniform `O(1)` bound on higher prime powers (`k ≥ 3`) in Soundararajan's Lemma 2

Source: https://mathoverflow.net/questions/405376
Credit: @yhay81

In verifying Lemma 2 of K. Soundararajan's *Moments of the Riemann Zeta Function*, the sum
over non-prime integers `n ≤ x` splits into prime squares `n = p^2` and higher prime powers
`n = p^k` (`k ≥ 3`), with the claim that the higher prime powers contribute a uniformly
bounded `O(1)` amount for all `σ ≥ 1/2`.

We formalize this uniform `O(1)` bound directly using the von Mangoldt function `Λ`:
there exists an absolute constant `C : ℝ` such that for every `σ ≥ 1/2` and all cutoffs
`N, M : ℕ`,
`∑_{p < N, p prime} ∑_{3 ≤ k < M} Λ(p^k) / ((p^k)^σ * log(p^k)) ≤ C`.
-/

namespace OMA.S_mo_405376

/-- The higher prime-power terms `n = p^k` (`k ≥ 3`) in Soundararajan's Lemma 2 sum are
uniformly bounded by an absolute constant `C` for all `σ ≥ 1/2`. -/
theorem main :
    ∃ C : ℝ, ∀ (σ : ℝ), (1 / 2 : ℝ) ≤ σ → ∀ (N M : ℕ),
      ∑ p ∈ (Finset.range N).filter Nat.Prime,
        ∑ k ∈ Finset.Ico 3 M,
          ArithmeticFunction.vonMangoldt (p ^ k) /
            (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤ C := by
  sorry

end OMA.S_mo_405376
