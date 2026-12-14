import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # Antidifferences (indefinite sums), summation by parts, and indefinite products
Source: https://mathoverflow.net/questions/42484
Credit: @yhay81

From the additive (antidifference / indefinite sum) and multiplicative
(indefinite product) calculus in MO 42484:
For any commutative ring `R` and sequences `f, g : ℕ → R` with forward
difference `Δ h k = h (k + 1) - h k`:
1. Discrete fundamental theorem of calculus:
   `∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0`, and any antidifference
   `G` satisfying `∀ k, G (k + 1) - G k = f k` is uniquely determined up to
   `G 0` by `G n = G 0 + ∑ k ∈ Finset.range n, f k`.
2. Summation by parts:
   `∑ k ∈ Finset.range n, f k * (g (k + 1) - g k) = f n * g n - f 0 * g 0 - ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1)`.
3. Multiplicative indefinite product: any sequence `G : ℕ → R` satisfying
   `∀ k, G (k + 1) = G k * f k` satisfies `G n = G 0 * ∏ k ∈ Finset.range n, f k`.
-/
namespace OMA.S_mo_42484

theorem main :
    ∀ (R : Type) [CommRing R] (f g : ℕ → R) (n : ℕ),
      (∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) - G k = f k) →
        G n = G 0 + ∑ k ∈ Finset.range n, f k) ∧
      (∑ k ∈ Finset.range n, f k * (g (k + 1) - g k) =
        f n * g n - f 0 * g 0 - ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1)) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) = G k * f k) →
        G n = G 0 * ∏ k ∈ Finset.range n, f k) := by
  sorry

end OMA.S_mo_42484
