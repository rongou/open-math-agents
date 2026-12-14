import Mathlib

namespace OMA.S_mo_486459

/-- The dyadic Schur–Hölder estimate for Besov space trilinear sums (MO 486459):
for `ε > 0`, conjugate exponents `q₁, q₂, q₃ > 1` with `1/q₁ + 1/q₂ + 1/q₃ = 1`,
any finite set `S` of dyadic frequency indices in `ℤ`, and any nonnegative sequences
`a, b, c : ℤ → ℝ` (representing `2^(l*s₁) ‖P_{2^l} f‖_{L^{p₁}}`, etc.),
the dyadic convolution sum `∑_{m ∈ S} (∑_{l ∈ S, l ≤ m} 2^(ε*(l - m)) a_l) b_m c_m`
is bounded by `(1 - 2^(-ε))⁻¹ ‖a‖_{ℓ^{q₁}} ‖b‖_{ℓ^{q₂}} ‖c‖_{ℓ^{q₃}}`. -/
theorem main :
    ∀ (ε q₁ q₂ q₃ : ℝ), 0 < ε → 1 < q₁ → 1 < q₂ → 1 < q₃ →
      1 / q₁ + 1 / q₂ + 1 / q₃ = 1 →
      ∀ (S : Finset ℤ) (a b c : ℤ → ℝ),
        (∀ k ∈ S, 0 ≤ a k) → (∀ k ∈ S, 0 ≤ b k) → (∀ k ∈ S, 0 ≤ c k) →
        ∑ m ∈ S, (∑ l ∈ S.filter (· ≤ m), (2 : ℝ) ^ (ε * ((l - m : ℤ) : ℝ)) * a l) * b m * c m ≤
          (1 - (2 : ℝ) ^ (-ε))⁻¹ *
            (∑ l ∈ S, a l ^ q₁) ^ (1 / q₁) *
            (∑ m ∈ S, b m ^ q₂) ^ (1 / q₂) *
            (∑ m ∈ S, c m ^ q₃) ^ (1 / q₃) := by
  sorry

end OMA.S_mo_486459
