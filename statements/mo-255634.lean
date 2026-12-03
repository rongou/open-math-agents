import Mathlib

/-!
# proving that $\mathcal{A}_\infty(X)$ is or is not norm-closed in $\mathcal{L}(X)$ for each Banach space $X$

Source: https://mathoverflow.net/questions/255634
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_255634

/-- The `ℓ_p` norm of a finitely supported real sequence `a : ℕ →₀ ℝ`. -/
noncomputable def ellPNorm (p : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  (a.sum fun _ c => |c| ^ p) ^ (1 / p)

/-- `T ∈ 𝒜_C(X)` (for parameter `p`) if for every sequence `(x_n)` in the closed unit ball `B_X`
and every `ε > 0`, there is a finitely supported sequence `a ∈ c₀₀` with
`‖∑ a_n T x_n‖ < ε ‖a‖_p` and `‖∑ a_n x_n‖ ≤ C ‖a‖_p`. -/
def memAC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p C : ℝ) (T : X →L[ℝ] X) : Prop :=
  ∀ (x : ℕ → X), (∀ n, ‖x n‖ ≤ 1) → ∀ ε : ℝ, 0 < ε →
    ∃ a : ℕ →₀ ℝ,
      ‖a.sum fun n c => c • T (x n)‖ < ε * ellPNorm p a ∧
      ‖a.sum fun n c => c • x n‖ ≤ C * ellPNorm p a

/-- The operator ideal `𝒜_∞(X) := ⋃_{0 < C < ∞} 𝒜_C(X)` in `ℒ(X)` (for parameter `p`). -/
def AInfty (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (X →L[ℝ] X) :=
  {T | ∃ C : ℝ, 0 < C ∧ memAC p C T}

/-- For every `1 < p < ∞` and every real Banach space `X`, is `𝒜_∞(X)` norm-closed in `ℒ(X)`? -/
theorem main :
    ∀ (p : ℝ), 1 < p →
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        IsClosed (AInfty p X) := by
  sorry

end OMA.S_mo_255634
