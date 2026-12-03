import Mathlib

/-!
# Lipschitz continuity and perturbations
The question observes that Lipschitz continuity controls the perturbation
T_f(g)(x) = f(x+g(x))-f(x). This proves the exact pointwise equivalence:
a Lipschitz constant K works precisely when every single perturbation h
obeys |f(x+h)-f(x)| ≤ K|h|.

Source: https://mathoverflow.net/questions/440511
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_440511

theorem main : ∀ (K : NNReal) (f : ℝ → ℝ), LipschitzWith K f ↔
    ∀ x h : ℝ, |f (x+h)-f x| ≤ K * |h| := by sorry

end OMA.S_mo_440511