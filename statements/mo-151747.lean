import Mathlib
/-!
# A terminating quadratic hypergeometric transformation
For the question about ₂F₁ transformations involving x(1−x), this is the
terminating a=−2 case of Kummer's quadratic transformation, for arbitrary
complex b with the displayed nonzero denominators. The finite sums are the
actual terminating hypergeometric series, not approximations.
Source: https://mathoverflow.net/questions/151747
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_151747

def rising (a : ℂ) (n : ℕ) : ℂ := ∏ i ∈ Finset.range n, (a + i)
noncomputable def trunc (a b c z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, rising a k * rising b k / (rising c k * (Nat.factorial k : ℂ)) * z^k

theorem main : ∀ (b x : ℂ), let c := b - 3/2
  c ≠ 0 → c+1 ≠ 0 → c+2 ≠ 0 → c+3 ≠ 0 →
  trunc (-2) b c (4*x*(1-x)) 3 = trunc (-4) (2*b) c x 5 := by sorry
end OMA.S_mo_151747