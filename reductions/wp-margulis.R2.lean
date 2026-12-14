import OMAStatements.S_wp_margulis

-- Credit: @bigdegenenergy
namespace OMA.R_wp_margulis_R2

open MeasureTheory OMA.S_wp_margulis Set
open scoped Pointwise

/-- In the orbit-charging case it is the Cartan itself that acts transitively
on a closed orbit of full measure, through the *given* point. -/
def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ μ : @Measure (LatticeSpace k) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ → ∀ x : LatticeSpace k,
    0 < μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y} →
    ∃ A : Subgroup (SL k), (∀ a, a ∈ A ↔ IsPositiveDiagonal a) ∧
      IsClosed (A : Set (SL k)) ∧ IsConnected (A : Set (SL k)) ∧
      let O := {y : LatticeSpace k | ∃ a ∈ A, a • x = y}
      IsClosed O ∧ μ O = 1

/-- The open remainder: every individual Cartan orbit has zero measure. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ μ : @Measure (LatticeSpace k) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ x : LatticeSpace k, μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y} = 0) →
    IsHomogeneous μ

theorem main : H1 → H2 → type_of% @OMA.S_wp_margulis.main := by
  intro charged diffuse k hk μ hprob hinv herg
  by_cases h : ∃ x : LatticeSpace k,
      0 < μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y}
  · obtain ⟨x, hx⟩ := h
    obtain ⟨A, hA, hcl, hconn, hO⟩ := charged k hk μ hprob hinv herg x hx
    exact ⟨A, x, hcl, hconn, fun a ha => (hA a).2 ha,
      fun a ha => hinv a ((hA a).1 ha), hO⟩
  · apply diffuse k hk μ hprob hinv herg
    intro x
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun hx => h ⟨x, hx⟩))

end OMA.R_wp_margulis_R2
