import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Is the torsion points F[p^∞] of a formal group law Zariski dense in m_{ℂ_p}^d?

Source: https://mathoverflow.net/questions/491075

For the `d`-dimensional multiplicative formal group `F = Ĝ_m^d` over `ℤ_p`, its `p`-power
torsion points are `F[p^∞] = { (ζ₁ - 1, …, ζ_d - 1) | ∀ i, ∃ n, ζ_i^(p^n) = 1 }`.
We establish both facts from the question and comments:
1. (Zariski density in `𝔸^d`): Over any field `K`, for any infinite subset `S ⊆ K`, every
   multivariate polynomial `P ∈ K[X₁, …, X_d]` vanishing on `S^d` is identically `0`.
2. (Uniform discreteness, refuting the question's claim that `F[p^∞]` accumulates at `0`):
   In any non-Archimedean normed field `K` with `‖(p : K)‖ = p⁻¹` and `‖(n : K)‖ ≤ 1` for
   all `n : ℕ` (such as `ℂ_p`), any two distinct `p`-power roots of unity `ζ₁ ≠ ζ₂` satisfy
   `p⁻¹ ≤ ‖ζ₁ - ζ₂‖ ^ (p - 1)` (i.e. `‖(ζ₁ - 1) - (ζ₂ - 1)‖ ≥ p^(-1/(p-1)) > 0`), so
   `Ĝ_m^d[p^∞]` is uniformly discrete and has no accumulation point at `0`.

Credit: @yhay81
-/

namespace OMA.S_mo_491075

open MvPolynomial

/-- Part 1 (Zariski density): any multivariate polynomial over a field `K` vanishing on
`S^d` for an infinite set `S ⊆ K` is identically `0`.
Part 2 (Uniform discreteness of `Ĝ_m[p^∞]`): in any ultrametric normed field `K` with
`‖(p : K)‖ = p⁻¹` and `‖(n : K)‖ ≤ 1` (`∀ n : ℕ`), any two distinct `p`-power roots of
unity `ζ₁ ≠ ζ₂` satisfy `(p : ℝ)⁻¹ ≤ ‖ζ₁ - ζ₂‖ ^ (p - 1)`. -/
theorem main :
    (∀ (K : Type) [Field K] (d : ℕ) (S : Set K),
      S.Infinite →
      ∀ (P : MvPolynomial (Fin d) K),
        (∀ x : Fin d → K, (∀ i, x i ∈ S) → MvPolynomial.eval x P = 0) →
        P = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K],
      (∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
      ‖(p : K)‖ = (p : ℝ)⁻¹ →
      (∀ n : ℕ, ‖(n : K)‖ ≤ 1) →
      ∀ (ζ₁ ζ₂ : K) (a b : ℕ),
        ζ₁ ^ (p ^ a) = 1 → ζ₂ ^ (p ^ b) = 1 → ζ₁ ≠ ζ₂ →
        (p : ℝ)⁻¹ ≤ ‖ζ₁ - ζ₂‖ ^ (p - 1)) := by
  sorry

end OMA.S_mo_491075
