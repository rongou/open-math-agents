import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! # A (1,1)-form on E₁ × E₂ not in the ℂ-span of the Néron–Severi group
Source: https://mathoverflow.net/questions/384365

The question asks for a concrete example of a `(1,1)`-form on a projective
complex manifold that does not lie in the `ℂ`-span of `Pic(M)`.

As noted in the comments, for the product of two non-isogenous elliptic curves
`E₁ = ℂ / Λ₁` (`Λ₁ = ℤ + iℤ`) and `E₂ = ℂ / Λ₂` (`Λ₂ = ℤ + i√2 ℤ`),
`H^{1,1}(E₁ × E₂)` is 4-dimensional (represented by `2 × 2` complex matrices
`H` corresponding to `∑ H_{jk} dz_j ∧ d z̄_k`), while the Néron–Severi classes
(whose associated Riemann form `Im(zᵀ H w̄)` is integer-valued on
`(Λ₁ × Λ₂) × (Λ₁ × Λ₂)`) are diagonal (`H_{01} = H_{10} = 0`), so the
`(1,1)`-form `dz₁ ∧ d z̄₂` does not lie in `span_ℂ(NS(E₁ × E₂))`.

We formalize:
(1) `Hom(E₁, E₂) = 0`: no nonzero `α ∈ ℂ` satisfies `α · Λ₁ ⊆ Λ₂`;
(2) every integral `(1,1)`-class `H ∈ NS` has `H 0 1 = 0` and `H 1 0 = 0`;
(3) the `(1,1)`-form `dz1_wedge_dz2bar` does not lie in `Submodule.span ℂ NS`.

Credit: @yhay81
-/

namespace OMA.S_mo_384365

/-- The Gaussian lattice `Λ₁ = ℤ + iℤ ⊂ ℂ`. -/
def Λ₁ : Set ℂ :=
  { z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I }

/-- The lattice `Λ₂ = ℤ + i√2 ℤ ⊂ ℂ`. -/
def Λ₂ : Set ℂ :=
  { z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I }

/-- The set of `(1,1)`-forms `H ∈ M₂(ℂ)` whose alternating form
`E_H(z, w) = Im(∑_{j,k} H_{jk} z_j w̄_k)` is integer-valued on `(Λ₁ × Λ₂)²`,
which contains the Néron–Severi group `NS(E₁ × E₂)`. -/
def NS : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { H | ∀ (z₁ w₁ : ℂ), z₁ ∈ Λ₁ → w₁ ∈ Λ₁ →
        ∀ (z₂ w₂ : ℂ), z₂ ∈ Λ₂ → w₂ ∈ Λ₂ →
          ∃ m : ℤ,
            (H 0 0 * z₁ * starRingEnd ℂ w₁ +
             H 0 1 * z₁ * starRingEnd ℂ w₂ +
             H 1 0 * z₂ * starRingEnd ℂ w₁ +
             H 1 1 * z₂ * starRingEnd ℂ w₂).im = (m : ℝ) }

/-- The `(1,1)`-form `dz₁ ∧ d z̄₂` represented as the matrix unit `E_{01}`. -/
def dz1_wedge_dz2bar : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem main :
    (∀ α : ℂ, (∀ z ∈ Λ₁, α * z ∈ Λ₂) → α = 0) ∧
    (∀ H ∈ NS, H 0 1 = 0 ∧ H 1 0 = 0) ∧
    (dz1_wedge_dz2bar ∉ Submodule.span ℂ NS) := by
  sorry

end OMA.S_mo_384365
