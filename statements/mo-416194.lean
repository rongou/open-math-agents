import Mathlib

namespace OMA.S_mo_416194

/-- By the splitting principle for `E^*(BU(n)) ≅ π_*[x_1, ..., x_n]^{Σ_n} = π_*[c_1, ..., c_n]`,
the Conner-Floyd Chern classes `c_k` are the elementary symmetric polynomials in `x_1, ..., x_n`,
and the classes dual to the monomials `β_2`, `β_1 β_2`, and `β_3` in `E_*(BU)` are the monomial
symmetric polynomials `m_(2)`, `m_(2,1)`, and `m_(3)`. This theorem expresses them explicitly in
terms of `c_1, c_2, c_3`:
- dual to `β_2`: `m_(2) = c_1 ^ 2 - 2 * c_2`
- dual to `β_1 β_2`: `m_(2,1) = c_1 * c_2 - 3 * c_3`
- dual to `β_3`: `m_(3) = c_1 ^ 3 - 3 * c_1 * c_2 + 3 * c_3`. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℤ),
    let c₁ : ℤ := ∑ i : Fin n, x i
    let c₂ : ℤ := ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0
    let c₃ : ℤ :=
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then x i * x j * x k else 0
    (∑ i : Fin n, x i ^ 2 = c₁ ^ 2 - 2 * c₂) ∧
    (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i ^ 2 * x j else 0) = c₁ * c₂ - 3 * c₃) ∧
    (∑ i : Fin n, x i ^ 3 = c₁ ^ 3 - 3 * c₁ * c₂ + 3 * c₃) := by
  sorry

end OMA.S_mo_416194
