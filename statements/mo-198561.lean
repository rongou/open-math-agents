import Mathlib

/-!
# Integrality of Polynomial Growth Degree of Finitely Generated Groups

Problem: `mo-198561`
Reference: https://mathoverflow.net/questions/198561

Let `Γ = ⟨S⟩` be a finitely generated group with finite symmetric generating set `S`
(containing `1`), and let `S^n` denote the ball of radius `n` in the word metric.
Then the limit in `[0, +∞]` of `log |S^n| / log n` as `n → ∞` exists, and whenever it is
finite it is a non-negative integer.
-/

namespace OMA.S_mo_198561

open Filter

/-- The ball of radius `n` in `Γ` with respect to a finite subset `S ⊆ Γ` (`S^0 = {1}`,
`S^{n+1} = S^n · S`). -/
def cayleyBall {Γ : Type} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | n + 1 => (cayleyBall S n).biUnion fun g => S.image fun s => g * s

theorem main :
    ∀ (Γ : Type) [Group Γ] [DecidableEq Γ] (S : Finset Γ),
      (1 : Γ) ∈ S →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set Γ) = ⊤ →
      Tendsto (fun n : ℕ => Real.log ((cayleyBall S n).card : ℝ) / Real.log (n : ℝ))
          atTop atTop ∨
        ∃ d : ℕ,
          Tendsto (fun n : ℕ => Real.log ((cayleyBall S n).card : ℝ) / Real.log (n : ℝ))
            atTop (nhds (d : ℝ)) := by
  sorry

end OMA.S_mo_198561
