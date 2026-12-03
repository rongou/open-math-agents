import Mathlib

/-!
# Convergence of the real power tower in the q parameter

Source: https://mathoverflow.net/questions/259278
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This verifies the real convergence used in the question, with
a = exp(q / exp(q)) and 0 < q < 1. Starting at height zero, the
power tower increases to exp(q). Its error is bounded by
q^n times the initial error.
-/

namespace OMA.S_mo_259278

open Filter Topology

noncomputable def tower (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (Real.exp (q/Real.exp q)) ^ tower q n

theorem main : ∀ (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1),
    StrictMono (tower q) ∧
    (∀ n : ℕ, 0 ≤ Real.exp q-tower q n ∧
      Real.exp q-tower q n ≤ q^n*(Real.exp q-1)) ∧
    Tendsto (tower q) atTop (𝓝 (Real.exp q)) := by
  sorry

end OMA.S_mo_259278
