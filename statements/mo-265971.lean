import Mathlib

/-!
# A finite test for a split lattice basis

Source: https://mathoverflow.net/questions/265971

The columns of a split basis must be minimal vectors. Cauchy–Schwarz
for the Gram inner product bounds each coordinate of a minimal vector
using the corresponding diagonal entry of the inverse Gram matrix.
Thus there is a finite search over integral matrices. The off-diagonal
block divided by sqrt(μ² - 1) is orthogonal for μ > 1. For μ = 1 the
off-diagonal block vanishes.
-/

namespace OMA.S_mo_265971

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def quadratic {n : ℕ} (A : Matrix (Index n) (Index n) ℝ)
    (z : Index n → ℤ) : ℝ :=
  ∑ i, ∑ j, (z i : ℝ) * A i j * (z j : ℝ)

def gram {n : ℕ} (A : Matrix (Index n) (Index n) ℝ)
    (W : Matrix (Index n) (Index n) ℤ) : Matrix (Index n) (Index n) ℝ :=
  let U := W.map (fun z : ℤ => (z : ℝ))
  U.transpose * A * U

noncomputable def splitGram {n : ℕ} (μ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Index n) (Index n) ℝ :=
  Matrix.fromBlocks (μ • 1) (Real.sqrt (μ ^ 2 - 1) • R)
    (Real.sqrt (μ ^ 2 - 1) • R.transpose) (μ • 1)

theorem main :
    ∀ (n : ℕ) (A : Matrix (Index n) (Index n) ℝ) (μ : ℝ),
      A.PosDef → 1 ≤ μ →
      (∀ z : Index n → ℤ, z ≠ 0 → μ ≤ quadratic A z) →
      (∃ z : Index n → ℤ, z ≠ 0 ∧ quadratic A z = μ) →
      ((∃ (W : Matrix (Index n) (Index n) ℤ) (R : Matrix (Fin n) (Fin n) ℝ),
          (W.det = 1 ∨ W.det = -1) ∧ R * R.transpose = 1 ∧ gram A W = splitGram μ R) ↔
        ∃ W : Matrix (Index n) (Index n) ℤ,
          (W.det = 1 ∨ W.det = -1) ∧
          (∀ i j, |(W i j : ℝ)| ≤ Real.sqrt (μ * (A⁻¹) i i)) ∧
          let K := gram A W
          K.toBlocks₁₁ = μ • 1 ∧ K.toBlocks₂₂ = μ • 1 ∧
          K.toBlocks₁₂ * K.toBlocks₁₂.transpose = (μ ^ 2 - 1) • 1) := by
  sorry

end OMA.S_mo_265971
