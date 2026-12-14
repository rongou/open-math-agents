import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Selberg's symmetry formula

Source: https://mathoverflow.net/questions/396237 (question body).
Credit: @yhay81

The question states Selberg's symmetry formula $L\Lambda + \Lambda * \Lambda = L^2 * \mu$,
where $L(n) = \log n$, $\Lambda$ is the von Mangoldt function, $\mu$ is the Möbius function,
and $*$ denotes Dirichlet convolution. Here $\Lambda$ is `ArithmeticFunction.vonMangoldt`,
$\mu$ is `ArithmeticFunction.moebius`, and Dirichlet convolution is written explicitly as
a sum over `Nat.divisors n`.

Not stated here: the recursive bound for $R(x) = \lfloor x \rfloor - \psi(x)$ asked about in
the question.
-/

namespace OMA.S_mo_396237

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      Real.log n * ArithmeticFunction.vonMangoldt n +
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) =
      ∑ d ∈ n.divisors, (Real.log d) ^ 2 * (ArithmeticFunction.moebius (n / d) : ℝ) := by
  sorry

end OMA.S_mo_396237
