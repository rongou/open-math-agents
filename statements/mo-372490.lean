import Mathlib

namespace OMA.S_mo_372490

/-- For a regular CW complex, the face poset of `(k-2)`-, `(k-1)`-, and `k`-cells satisfies
the diamond property: for every `k`-cell `σ` and `(k-2)`-cell `ρ`, the set of intermediate
`(k-1)`-cells `τ` with `ρ ≺ τ ≺ σ` has cardinality either `0` or `2`.
Given incidence matrices `D₁ : Matrix C₀ C₁ ℤ` and `D₂ : Matrix C₁ C₂ ℤ` supported on the
incidence relations `inc₀₁` and `inc₁₂`, the cellular boundary condition `D₁ * D₂ = 0` holds
if and only if the incidence numbers are balanced on every diamond: whenever `τ₁ ≠ τ₂` are
the two intermediate `(k-1)`-cells between `ρ` and `σ`,
`D₁ ρ τ₁ * D₂ τ₁ σ + D₁ ρ τ₂ * D₂ τ₂ σ = 0`. -/
theorem main :
    ∀ (C₀ C₁ C₂ : Type) [Fintype C₀] [Fintype C₁] [Fintype C₂]
      [DecidableEq C₀] [DecidableEq C₁] [DecidableEq C₂]
      (inc₀₁ : C₀ → C₁ → Prop) (inc₁₂ : C₁ → C₂ → Prop)
      [DecidableRel inc₀₁] [DecidableRel inc₁₂]
      (D₁ : Matrix C₀ C₁ ℤ) (D₂ : Matrix C₁ C₂ ℤ),
      (∀ ρ τ, ¬ inc₀₁ ρ τ → D₁ ρ τ = 0) →
      (∀ τ σ, ¬ inc₁₂ τ σ → D₂ τ σ = 0) →
      (∀ ρ σ,
        (Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ)).card = 0 ∨
        (Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ)).card = 2) →
      (D₁ * D₂ = 0 ↔
        ∀ ρ σ τ₁ τ₂, τ₁ ≠ τ₂ →
          inc₀₁ ρ τ₁ → inc₁₂ τ₁ σ → inc₀₁ ρ τ₂ → inc₁₂ τ₂ σ →
          D₁ ρ τ₁ * D₂ τ₁ σ + D₁ ρ τ₂ * D₂ τ₂ σ = 0) := by
  sorry

end OMA.S_mo_372490
