import Mathlib

/-!
Source: https://mathoverflow.net/questions/307750
Formalization: AI-generated with Codex, submitted by @Genbox.

The ambient functions 0 and (x+y-1)² agree on the line x+y=1, but their second x-derivatives there are 0 and 2. Thus values specified only on that line do not determine the ambient second derivative appearing in the PDE.
-/
namespace OMA.S_mo_307750

theorem main : ∀ y : ℝ,
    ((1 - y) + y - 1) ^ 2 = 0 ∧
    deriv (deriv (fun x : ℝ => (x + y - 1) ^ 2)) (1 - y) = 2 ∧
    deriv (deriv (fun _ : ℝ => (0 : ℝ))) (1 - y) = 0 := by sorry

end OMA.S_mo_307750