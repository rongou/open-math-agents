import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-! # Condenser capacity monotonicity and Hermite rational interpolation error bound
Source: https://mathoverflow.net/questions/263082
Credit: @yhay81

The question asks how to choose the analyticity domain `Ω ⊂ ℂ` (and contour
`∂Ω`) to optimize the asymptotic rate `exp(-1 / cap(A, ℂ \ Ω))` of rational
interpolation on a compact set `A ⊂ Ω` via Hermite's contour formula.

In the answer and comments, OP specifically asks whether enlarging `Ω` to `Ω'`
(`Ω ⊆ Ω'`) satisfies `cap(A, ℂ \ Ω') ≤ cap(A, ℂ \ Ω)` and hence improves the
asymptotic rate `exp(-1 / cap)`.

We formalize both components:
1. Monotonicity of condenser capacity: for any energy functional `E : M → M → ℝ`
   and support map `supp : M → Set ℂ`, defining the condenser energy
   `condenserEnergy E supp A B = sInf {E μ₁ μ₂ | supp μ₁ ⊆ A, supp μ₂ ⊆ B}`
   and capacity `condenserCap E supp A B = (condenserEnergy E supp A B)⁻¹`,
   whenever `Ω ⊆ Ω'`, the admissible pair set for `(A, Ω'ᶜ)` is nonempty, and
   the energy on `(A, Ωᶜ)` has a positive lower bound `c > 0`, we have:
   - `condenserEnergy E supp A Ωᶜ ≤ condenserEnergy E supp A Ω'ᶜ`,
   - `condenserCap E supp A Ω'ᶜ ≤ condenserCap E supp A Ωᶜ`,
   - `Real.exp (-1 / condenserCap E supp A Ω'ᶜ) ≤ Real.exp (-1 / condenserCap E supp A Ωᶜ)`.
2. Pointwise Hermite contour integrand bound: for `ℓ_n(z) = ∏ (z - a_k) / ∏ (z - b_k)`,
   if `‖ℓ_n z‖ ≤ M_A`, `0 < m_Ω ≤ ‖ℓ_n w‖`, `‖f w‖ ≤ M_f`, and `0 < δ ≤ ‖w - z‖`,
   then `‖(ℓ_n z / ℓ_n w) * (f w / (w - z))‖ ≤ (M_f / δ) * (M_A / m_Ω)`.
-/

namespace OMA.S_mo_263082

/-- Infimum mutual logarithmic energy of admissible measure pairs on `(A, B)`. -/
noncomputable def condenserEnergy {M : Type*} (E : M → M → ℝ) (supp : M → Set ℂ)
    (A B : Set ℂ) : ℝ :=
  sInf {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ B ∧ e = E μ₁ μ₂}

/-- Condenser capacity `cap(A, B) = (condenserEnergy E supp A B)⁻¹`. -/
noncomputable def condenserCap {M : Type*} (E : M → M → ℝ) (supp : M → Set ℂ)
    (A B : Set ℂ) : ℝ :=
  (condenserEnergy E supp A B)⁻¹

/-- Rational nodal function `ℓ_n(z) = ∏_{k} (z - a_k) / ∏_{k} (z - b_k)`. -/
noncomputable def nodalRat {n : ℕ} (a b : Fin n → ℂ) (z : ℂ) : ℂ :=
  (∏ k : Fin n, (z - a k)) / (∏ k : Fin n, (z - b k))

theorem main :
    (∀ {M : Type*} (E : M → M → ℝ) (supp : M → Set ℂ)
      (A Ω Ω' : Set ℂ) (c : ℝ),
      Ω ⊆ Ω' →
      0 < c →
      (∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ω'ᶜ) →
      (∀ μ₁ μ₂ : M, supp μ₁ ⊆ A → supp μ₂ ⊆ Ωᶜ → c ≤ E μ₁ μ₂) →
      condenserEnergy E supp A Ωᶜ ≤ condenserEnergy E supp A Ω'ᶜ ∧
      condenserCap E supp A Ω'ᶜ ≤ condenserCap E supp A Ωᶜ ∧
      Real.exp (-1 / condenserCap E supp A Ω'ᶜ) ≤
        Real.exp (-1 / condenserCap E supp A Ωᶜ)) ∧
    (∀ {n : ℕ} (a b : Fin n → ℂ) (f : ℂ → ℂ) (z w : ℂ)
      (M_A m_Ω M_f δ : ℝ),
      ‖nodalRat a b z‖ ≤ M_A →
      0 < m_Ω →
      m_Ω ≤ ‖nodalRat a b w‖ →
      ‖f w‖ ≤ M_f →
      0 < δ →
      δ ≤ ‖w - z‖ →
      ‖(nodalRat a b z / nodalRat a b w) * (f w / (w - z))‖ ≤
        (M_f / δ) * (M_A / m_Ω)) := by
  sorry

end OMA.S_mo_263082
