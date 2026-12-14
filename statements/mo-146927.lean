import Mathlib

namespace OMA.S_mo_146927

/-- On the Fourier side of `L²(𝕋)` (identified with `ℓ²(ℤ)`), there exist families of
linear operators `D s` (Bessel differentiation) and `J s` (Bessel fractional integration)
defined for all real `s > 0` such that:
1. For every `s > 0`, `{f ∈ ℓ²(ℤ) | D s f ∈ ℓ²(ℤ)}` equals the image of `ℓ²(ℤ)` under `J s`.
2. For every `k : ℕ`, `f ∈ ℓ²(ℤ) ∧ D k f ∈ ℓ²(ℤ)` holds if and only if `n ↦ (n : ℝ) ^ j * f n`
   belongs to `ℓ²(ℤ)` for all `j ≤ k` (the classical `W^{k,2}` Sobolev space). -/
theorem main :
    ∃ (D J : ℝ → (ℤ → ℝ) → (ℤ → ℝ)),
      (∀ s > 0, ∀ f : ℤ → ℝ,
        (Summable (fun n : ℤ => (f n) ^ 2) ∧ Summable (fun n : ℤ => (D s f n) ^ 2)) ↔
          ∃ g : ℤ → ℝ, Summable (fun n : ℤ => (g n) ^ 2) ∧ f = J s g) ∧
      (∀ (k : ℕ) (f : ℤ → ℝ),
        (Summable (fun n : ℤ => (f n) ^ 2) ∧ Summable (fun n : ℤ => (D (k : ℝ) f n) ^ 2)) ↔
          ∀ j : ℕ, j ≤ k → Summable (fun n : ℤ => ((n : ℝ) ^ j * f n) ^ 2)) := by
  sorry

end OMA.S_mo_146927
