import Mathlib

namespace OMA.S_mo_225993

/-- Does Coppersmith's method always find a nontrivial factor of integers of the
form `n = a * (2^k * b + 1)`?
Source: https://mathoverflow.net/questions/225993 -/
theorem main :
    ∀ (k a b n : ℕ),
      n = a * (2^k * b + 1) →
      1 < a →
      a < 2^k * b + 1 →
      (b : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) →
      let P : Polynomial ℤ := Polynomial.C ((2 : ℤ)^k) * Polynomial.X + Polynomial.C 1
      let B : ℤ := ⌈Real.sqrt n⌉
      let X : ℤ := ⌊(n : ℝ) ^ ((1 : ℝ) / 4 - 0.05)⌋
      P.natDegree = 1 ∧
      (X : ℝ) < Real.exp (Real.log (B : ℝ) ^ 2 /
        ((P.natDegree : ℝ) * Real.log (n : ℝ))) ∧
      ∃ x : ℤ, x = (b : ℤ) ∧ |x| ≤ X ∧
        let d := Int.gcd (n : ℤ) (P.eval x)
        B ≤ (d : ℤ) ∧ 1 < d ∧ d < n ∧ d ∣ n := by
  sorry

end OMA.S_mo_225993
