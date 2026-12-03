import Mathlib

/-!
# The convex splitting `B = B⁺ - B⁻` for Lotka–Volterra interaction matrices

Source: https://arxiv.org/abs/2205.09213, Lemma `l: bpm` in the section on convex splitting for
de-singularized systems (Won E Hong, "Convergence problems in Nonlocal dynamics with
nonlinearity"): given `B ∈ ℝ^{N×N}`, let `B⁺ := λI + β𝟙𝟙ᵀ` where `λ > 0` is the spectral radius of
`B` and `β` is a maximum nonnegative off-diagonal element, or zero; then `B⁺` and `B⁻ := B⁺ - B`
are positive definite matrices with nonnegative entries.

Conventions: `B` is a real `N × N` matrix, taken symmetric as the interaction matrices in the
paper are (this only restricts the claim). The spectral radius `λ` is the largest `|μ|` over the
real spectrum of `B` (for symmetric `B` all eigenvalues are real), and `β` is the largest element
of `{0} ∪ {B i j : i ≠ j}`. `𝟙𝟙ᵀ` is the all-ones matrix and positive definiteness is Mathlib's
`Matrix.PosDef`. The statement is the lemma as printed, all four conclusions together.

Not stated: the convergence results for Lotka–Volterra type and concentration-dispersion
dynamics.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2205_09213

/-- `B⁺ = λI + β𝟙𝟙ᵀ`. -/
noncomputable def Bplus (N : ℕ) (lam beta : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  lam • (1 : Matrix (Fin N) (Fin N) ℝ) + beta • Matrix.of (fun _ _ => (1 : ℝ))

/-- For symmetric `B` with spectral radius `λ > 0` and `β = max(0, max_{i ≠ j} B i j)`, both
`B⁺` and `B⁻ = B⁺ - B` are positive definite with nonnegative entries. -/
theorem main : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (lam beta : ℝ), B.IsSymm →
    IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) lam → 0 < lam →
    IsGreatest (insert 0 {x | ∃ i j, i ≠ j ∧ B i j = x}) beta →
    (Bplus N lam beta).PosDef ∧ (Bplus N lam beta - B).PosDef ∧
    (∀ i j, 0 ≤ Bplus N lam beta i j) ∧ (∀ i j, 0 ≤ (Bplus N lam beta - B) i j) := by
  sorry

end OMA.S_arxiv_2205_09213
