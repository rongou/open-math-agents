import Mathlib

namespace OMA.S_mo_287690

/-- A uniform error bound with known preprocessing `f = id`. -/
def ErrorBound (g : ℝ → ℝ) (a b C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → |x - g (a * x + b)| ≤ C

/-- A deterministic measurement procedure either returns calibration parameters
or asks for the exact value of `g` at a chosen argument. -/
inductive Returns (step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ) (g : ℝ → ℝ) :
    List (ℝ × ℝ) → (ℝ × ℝ) → Prop where
  | done {h p} : step h = Sum.inl p → Returns step g h p
  | query {h p q} : step h = Sum.inr q →
      Returns step g ((q, g q) :: h) p → Returns step g h p

/--
Title: Optimizing input of an unknown function
Source: https://mathoverflow.net/questions/287690

Even with identity preprocessing and arbitrary exact adaptive measurements of
`g`, no procedure terminating after finitely many measurements on every `g`
can guarantee any fixed finite additive tolerance from the best uniform
error over the positive inputs. The comparison is to any competing finite
uniform bound, so no assumption that the optimal parameters exist is needed.
-/
theorem main :
    ∀ ε : ℝ, 0 ≤ ε →
    ¬ ∃ step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ,
      ∀ g : ℝ → ℝ, ∃ p : ℝ × ℝ, Returns step g [] p ∧
        ∀ a b C : ℝ, ErrorBound g a b C → ErrorBound g p.1 p.2 (C + ε) := by
  sorry

end OMA.S_mo_287690
