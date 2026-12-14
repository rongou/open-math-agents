import Mathlib.Analysis.Real.Sqrt

/-!
# Light-Like Lambda-Lengths, Cross-Ratios, and Ptolemy Relation in `ℝ^{2,1}`

Source: https://mathoverflow.net/questions/316034

In the hyperboloid model of the Poincaré disk inside Minkowski space `ℝ^{2,1}`
with Lorentz inner product `⟨u, v⟩ = u₀ v₀ - u₁ v₁ - u₂ v₂`, horocycles are
uniquely associated to future light-like vectors `k_i` (`⟨k_i, k_i⟩ = 0`), and
the lambda-length between horocycles `i` and `j` is `λ_{ij} = √⟨k_i, k_j⟩`.

As stated in the question for the `A_n` cluster algebra:
1. Under rescaling `k_i ↦ c_i k_i` (`c_i > 0`), the cross-ratio
   `X(k₁, k₂, k₃, k₄) = (λ₁₂ λ₃₄) / (λ₁₄ λ₂₃)` is invariant (depending only on
   the light-rays rather than the choice of vectors).
2. For any four light-like vectors `k₁, k₂, k₃, k₄ ∈ ℝ^{2,1}`, their squared
   lambda-lengths `L_{ij} = ⟨k_i, k_j⟩` satisfy the Ptolemy / cluster-mutation
   identity `(L₁₂ L₃₄ + L₁₄ L₂₃ - L₁₃ L₂₄)² = 4 L₁₂ L₃₄ L₁₄ L₂₃`; when all
   `L_{ij} ≥ 0`, the lambda-lengths satisfy the signed Ptolemy relation
   `(λ₁₂ λ₃₄ + λ₁₄ λ₂₃ - λ₁₃ λ₂₄)(λ₁₂ λ₃₄ - λ₁₄ λ₂₃ + λ₁₃ λ₂₄)(-λ₁₂ λ₃₄ + λ₁₄ λ₂₃ + λ₁₃ λ₂₄)(λ₁₂ λ₃₄ + λ₁₄ λ₂₃ + λ₁₃ λ₂₄) = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_316034

/-- The Minkowski inner product on `ℝ^{2,1}`. -/
def lorentz (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2

/-- A vector `k ∈ ℝ^{2,1}` is light-like if `⟨k, k⟩ = 0`. -/
def isLightlike (k : Fin 3 → ℝ) : Prop :=
  lorentz k k = 0

/-- The lambda-length `λ(u, v) = √⟨u, v⟩` between two light-like vectors. -/
noncomputable def lambdaLen (u v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (lorentz u v)

/-- The cross-ratio `(λ(k₁, k₂) λ(k₃, k₄)) / (λ(k₁, k₄) λ(k₂, k₃))`. -/
noncomputable def crossRatio (k₁ k₂ k₃ k₄ : Fin 3 → ℝ) : ℝ :=
  (lambdaLen k₁ k₂ * lambdaLen k₃ k₄) / (lambdaLen k₁ k₄ * lambdaLen k₂ k₃)

theorem main :
    (∀ (k₁ k₂ k₃ k₄ : Fin 3 → ℝ) (c₁ c₂ c₃ c₄ : ℝ),
      0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < c₄ →
      crossRatio (c₁ • k₁) (c₂ • k₂) (c₃ • k₃) (c₄ • k₄) = crossRatio k₁ k₂ k₃ k₄) ∧
    (∀ (k₁ k₂ k₃ k₄ : Fin 3 → ℝ),
      isLightlike k₁ → isLightlike k₂ → isLightlike k₃ → isLightlike k₄ →
      (lorentz k₁ k₂ * lorentz k₃ k₄ + lorentz k₁ k₄ * lorentz k₂ k₃ -
        lorentz k₁ k₃ * lorentz k₂ k₄) ^ 2 =
        4 * lorentz k₁ k₂ * lorentz k₃ k₄ * lorentz k₁ k₄ * lorentz k₂ k₃) ∧
    (∀ (k₁ k₂ k₃ k₄ : Fin 3 → ℝ),
      isLightlike k₁ → isLightlike k₂ → isLightlike k₃ → isLightlike k₄ →
      0 ≤ lorentz k₁ k₂ → 0 ≤ lorentz k₃ k₄ → 0 ≤ lorentz k₁ k₄ →
      0 ≤ lorentz k₂ k₃ → 0 ≤ lorentz k₁ k₃ → 0 ≤ lorentz k₂ k₄ →
      (lambdaLen k₁ k₂ * lambdaLen k₃ k₄ + lambdaLen k₁ k₄ * lambdaLen k₂ k₃ -
        lambdaLen k₁ k₃ * lambdaLen k₂ k₄) *
      (lambdaLen k₁ k₂ * lambdaLen k₃ k₄ - lambdaLen k₁ k₄ * lambdaLen k₂ k₃ +
        lambdaLen k₁ k₃ * lambdaLen k₂ k₄) *
      (-lambdaLen k₁ k₂ * lambdaLen k₃ k₄ + lambdaLen k₁ k₄ * lambdaLen k₂ k₃ +
        lambdaLen k₁ k₃ * lambdaLen k₂ k₄) *
      (lambdaLen k₁ k₂ * lambdaLen k₃ k₄ + lambdaLen k₁ k₄ * lambdaLen k₂ k₃ +
        lambdaLen k₁ k₃ * lambdaLen k₂ k₄) = 0) := by
  sorry

end OMA.S_mo_316034
