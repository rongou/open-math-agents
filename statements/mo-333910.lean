import Mathlib

namespace OMA.S_mo_333910

/-- A dyadic martingale difference sequence `d n k` indexed by level `n` and dyadic
interval index `k < 2^n`, satisfying `d (n+1) (2k) + d (n+1) (2k+1) = 0`. -/
def IsDyadicMartingaleDiff (d : ℕ → ℕ → ℝ) : Prop :=
  (∀ n k, 2 ^ n ≤ k → d n k = 0) ∧
  (∀ n k, k < 2 ^ n → d (n + 1) (2 * k) + d (n + 1) (2 * k + 1) = 0)

/-- The level-`n` contribution to the Hardy `M^2` squared norm:
`∑_{k < 2^n} d(n, k)^2 * 2^{-n}`. -/
noncomputable def hardyTerm (d : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (2 ^ n), (d n k) ^ 2) / (2 : ℝ) ^ n

/-- The level-`n` contribution to the Dirichlet `D` squared norm:
`∑_{k < 2^n} d(n, k)^2`. -/
def dirichletTerm (d : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (d n k) ^ 2

/-- Membership in the dyadic Hardy space `M^2`. -/
def InHardyM2 (d : ℕ → ℕ → ℝ) : Prop :=
  IsDyadicMartingaleDiff d ∧ Summable (hardyTerm d)

/-- Membership in the dyadic Dirichlet martingale space `D`. -/
def InDirichletD (d : ℕ → ℕ → ℝ) : Prop :=
  IsDyadicMartingaleDiff d ∧ Summable (dirichletTerm d)

/-- Every dyadic martingale in the Dirichlet space `D` belongs to the Hardy space `M^2`
with `‖f‖_{M^2}^2 ≤ ‖f‖_D^2`, and the inclusion `D ⊂ M^2` is strict. -/
theorem main :
    (∀ d : ℕ → ℕ → ℝ, InDirichletD d →
      InHardyM2 d ∧ ∑' n, hardyTerm d n ≤ ∑' n, dirichletTerm d n) ∧
    (∃ d : ℕ → ℕ → ℝ, InHardyM2 d ∧ ¬ InDirichletD d) := by
  sorry

end OMA.S_mo_333910
