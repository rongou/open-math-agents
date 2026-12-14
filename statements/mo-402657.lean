import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Vanishing and prime values of the logarithmic Möbius convolution `f(n)`

Source: https://mathoverflow.net/questions/402657, answer ("With
$f(n) := -\frac{1}{2} \sum_{ab=n} \mu(a)\mu(b) |\log(b/a)|$. The function $f(n) = 0$
except if $n = m k^2$ with $|\mu(mk)| = 1$. In this case $f(n) = f(m)$.").

In Mathlib, the Möbius function is `ArithmeticFunction.moebius` (`μ`). We define
`f n := -(1 / 2 : ℝ) * ∑ d ∈ n.divisors, (μ d : ℝ) * (μ (n / d) : ℝ) *
|Real.log ((d : ℝ) / ((n / d : ℕ) : ℝ))|` and state three exact properties:
1. `f n = 0` whenever `p ^ 3 ∣ n` for some prime `p`;
2. `f (k ^ 2) = 0` for every squarefree `k : ℕ`;
3. `f p = Real.log p` for every prime `p`.

Credit: @yhay81

Not stated here: the integral identity `I = ∑ f(n) / n` or the question's main inquiry about
closed-form expressions for `∫ |ζ(1 + it)|⁻² t⁻² dt`.
-/

namespace OMA.S_mo_402657

open ArithmeticFunction

noncomputable def f (n : ℕ) : ℝ :=
  -(1 / 2 : ℝ) *
    ∑ d ∈ n.divisors,
      (moebius d : ℝ) * (moebius (n / d) : ℝ) *
        |Real.log ((d : ℝ) / ((n / d : ℕ) : ℝ))|

theorem main :
    (∀ (n p : ℕ), p.Prime → p ^ 3 ∣ n → f n = 0) ∧
    (∀ k : ℕ, Squarefree k → f (k ^ 2) = 0) ∧
    (∀ p : ℕ, p.Prime → f p = Real.log p) := by
  sorry

end OMA.S_mo_402657
