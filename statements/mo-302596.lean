import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The product formula for `ℚ`

Source: https://mathoverflow.net/questions/302596, question body ("This is motivated by
the number field case, where $X = \operatorname{Spec}(\mathcal{O}_K)$ and $f \in K$ is an
element in the number field" and the product formula).

We formalize the product formula for `K = ℚ`: for every nonzero rational number `x : ℚ`,
the product of its archimedean absolute value `|(x : ℝ)|` and its non-archimedean absolute
values `(p : ℝ) ^ (-padicValRat p x)` over all primes `p` dividing its reduced numerator
or denominator equals `1`.

Credit: @yhay81

Not stated here: the product formula for general number fields `K` or the question's main
problem on an analogous product formula for function fields of arithmetic surfaces.
-/

namespace OMA.S_mo_302596

theorem main :
    ∀ x : ℚ, x ≠ 0 →
      |(x : ℝ)| *
        ∏ p ∈ x.num.natAbs.primeFactors ∪ x.den.primeFactors,
          (p : ℝ) ^ (-padicValRat p x) = 1 := by
  sorry

end OMA.S_mo_302596
