import Mathlib.Data.Set.Basic

/-! # Determinacy over 𝒫(X) yields a choice function on 𝒫(X) \ {∅}
Source: https://mathoverflow.net/questions/426275

In the discussion of strong determinacy principles (`AD_{𝒫(ℝ)}`) in Zermelo set
theory, the comment notes that determinacy for games over `𝒫(X)` directly yields
a choice function on `𝒫(X) \ {∅}` (which for `X = ℝ` well-orders `ℝ`,
contradicting `AD`).

We formalize this 2-move game on `Set X` (`𝒫(X)`): Player I plays `A : Set X`,
Player II responds with `B : Set X`, and Player II wins (`WinII A B`) iff
`A = ∅` or `∃ x ∈ A, B = {x}`. We prove:
(1) Player I has no winning strategy;
(2) Determinacy of this game yields a winning strategy `σ : Set X → Set X` for
    Player II whose singleton output uniquely selects an element of every
    nonempty subset `A : Set X` (`∀ A : Set X, A.Nonempty → ∃! x : X, x ∈ A ∧ σ A = {x}`),
    explicitly defining a choice function on `𝒫(X) \ {∅}`.

Credit: @yhay81
-/

namespace OMA.S_mo_426275

/-- Payoff for Player II in the 2-move choice game over `Set X`:
Player II wins iff `A = ∅` or `B` is a singleton `{x}` with `x ∈ A`. -/
def WinII {X : Type} (A B : Set X) : Prop :=
  A = ∅ ∨ ∃ x ∈ A, B = {x}

theorem main :
    ∀ (X : Type),
      (¬ ∃ A : Set X, ∀ σ : Set X → Set X, ¬ WinII A (σ A)) ∧
      (((∃ A : Set X, ∀ σ : Set X → Set X, ¬ WinII A (σ A)) ∨
        (∃ σ : Set X → Set X, ∀ A : Set X, WinII A (σ A))) →
        ∃ σ : Set X → Set X,
          ∀ A : Set X, A.Nonempty → ∃! x : X, x ∈ A ∧ σ A = {x}) := by
  sorry

end OMA.S_mo_426275
