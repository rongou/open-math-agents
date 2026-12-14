import Mathlib

/-!
# Nekrasov-type product of two Young diagrams as a product of linear factors
Source: https://mathoverflow.net/questions/195862

The asker wants to show that the product `Z` of the arm-leg factors attached to two Young
diagrams `R₁`, `R₂` (the Nekrasov factor of the instanton partition function, specialised to a
single variable `b`) is a product `∏_k (1 + b k)^(-C_k)`, where the integers `C_k` are the Laurent
coefficients of `f_{R₁} + f_{R₂} + f_{R₁} f_{R₂} (q + q⁻¹ - 2)`, `f_R(q) = ∑_{(i,j) ∈ R} q^(j-i)`.

The claim below is the identity in the form in which it is true.  Two readings of the typed
formula were adjusted (both checked on all pairs of diagrams with at most 3 boxes each):
* the product in `Z` runs once over the boxes `s ∈ R₁` (first factor) and once over the boxes
  `s' ∈ R₂` (second factor), as in the Nekrasov formula, and
* the transpose has to be taken of `R₁` (not of `R₂`); equivalently `k ↦ -k`, i.e. `b ↦ -b`.

Conventions: Mathlib's `YoungDiagram` with cells `(i, j)` indexed from `0`; `rowLen`, `colLen` are the
row and column lengths, so the asker's `a_R(i,j) = μ_i - j` and `l_R(i,j) = μ^t_j - i` (indexed from `1`)
become `rowLen i - j - 1` and `colLen j - i - 1`; they make sense (and may be negative) for cells
outside the diagram.  `C_k` is the coefficient of `q^k` (a Laurent polynomial in `LaurentPolynomial ℤ`).
`b` is any real number; zero factors are allowed (Lean's `0⁻¹ = 0` is consistent on both sides, since
the exponents agree).
-/

open LaurentPolynomial

namespace OMA.S_mo_195862

/-- arm `a_R(i,j) = μ_i - j` of a (possibly outside) box, boxes counted from `0`. -/
def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℤ := (μ.rowLen c.1 : ℤ) - c.2 - 1

/-- leg `l_R(i,j) = μ^t_j - i` of a (possibly outside) box, boxes counted from `0`. -/
def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℤ := (μ.colLen c.2 : ℤ) - c.1 - 1

/-- the content generating function `f_R(q) = ∑_{(i,j) ∈ R} q^(j-i)` as a Laurent polynomial. -/
noncomputable def ch (R : YoungDiagram) : LaurentPolynomial ℤ :=
  ∑ c ∈ R.cells, T ((c.2 : ℤ) - c.1)

/-- the coefficient `C_k(R₁, R₂)` of `q^k` in `f_{R₁} + f_{R₂} + f_{R₁} f_{R₂} (q + q⁻¹ - 2)`. -/
noncomputable def Ck (R₁ R₂ : YoungDiagram) (k : ℤ) : ℤ :=
  (ch R₁ + ch R₂ + ch R₁ * ch R₂ * (T 1 + T (-1) - 2)).coeff k

theorem main : ∀ (R₁ R₂ : YoungDiagram) (b : ℝ),
    (∏ s ∈ R₁.cells, (1 - b * ((leg R₂ s + arm R₁ s + 1 : ℤ) : ℝ))⁻¹) *
      (∏ s ∈ R₂.cells, (1 + b * ((leg R₁ s + arm R₂ s + 1 : ℤ) : ℝ))⁻¹) =
    ∏ᶠ k : ℤ, (1 + b * (k : ℝ)) ^ (-(Ck R₁.transpose R₂ k)) := by
  sorry

end OMA.S_mo_195862
