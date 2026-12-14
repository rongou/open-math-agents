import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Conditional bound on RH for `Re(∑_{p ≤ √x} (1/2) / p^{1 + 2it})`: higher prime-power bound

Source: https://mathoverflow.net/questions/331720
Credit: @yhay81

In the discussion of Soundararajan–Harper's explicit-formula estimate for
`∑_{n ≤ x} Λ(n) n^{-2it}`, the author asks how to show that the contribution from higher
prime powers `n = p^k` (`k ≥ 2`) is negligible compared to the prime sum.

We formalize the explicit unconditional upper bound:
1. **Triangle-inequality reduction to `ψ(N) - θ(N)`:** For every `N : ℕ` and `t : ℝ`,
   `‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n`.
2. **Sharp elementary `√N log N` bound on `ψ(N) - θ(N)`:** For every `N ≥ 1`,
   `∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n ≤ Real.sqrt N * Real.log N`.
3. **Combined bound on the twisted higher prime-power sum:** For every `N ≥ 1` and `t : ℝ`,
   `‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤ Real.sqrt N * Real.log N`.
-/

namespace OMA.S_mo_331720

open ArithmeticFunction

theorem main :
    (∀ (N : ℕ) (t : ℝ),
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ∧
    (∀ (N : ℕ), 1 ≤ N →
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ∧
    (∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
  sorry

end OMA.S_mo_331720
