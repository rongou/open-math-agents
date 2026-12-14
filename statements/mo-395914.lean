import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Shabat polynomial properties of Chebyshev polynomials (the A_n dessin d'enfant)
Source: https://mathoverflow.net/questions/395914
Credit: @yhay81

The $A_n$ Dynkin diagram as a Shabat tree produces the $n$-th Chebyshev polynomial
$T_n \in \mathbb{C}[X]$ (`Polynomial.Chebyshev.T ℂ n`). For every $n \ge 1$, $T_n$
satisfies the characteristic properties of the $A_n$ Shabat polynomial:
1. **Pell / ramification identity:** $T_n(X)^2 - 1 = (X^2 - 1)\, U_{n-1}(X)^2$,
   where $T_n'(X) = n\, U_{n-1}(X)$.
2. **Shabat critical-value property over $\mathbb{C}$:** every complex critical point
   $z \in \mathbb{C}$ of $T_n$ (i.e. $T_n'(z) = 0$) has critical value $T_n(z) \in \{-1, 1\}$.
3. **Exact critical points and alternating values:** the complex critical points of $T_n$
   are precisely the $n - 1$ real points $\cos(k\pi / n)$ for $1 \le k < n$, and at each
   such point $T_n(\cos(k\pi / n)) = (-1)^k$.
-/
namespace OMA.S_mo_395914

open Polynomial.Chebyshev

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ((T ℂ n) ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * (U ℂ ((n : ℤ) - 1)) ^ 2) ∧
      (∀ z : ℂ, (T ℂ n).derivative.eval z = 0 →
        (T ℂ n).eval z = 1 ∨ (T ℂ n).eval z = -1) ∧
      (∀ z : ℂ, (T ℂ n).derivative.eval z = 0 ↔
        ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ z = (Real.cos ((k : ℝ) * Real.pi / n) : ℂ)) ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        (T ℂ n).eval (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) = (-1 : ℂ) ^ k) := by
  sorry

end OMA.S_mo_395914
