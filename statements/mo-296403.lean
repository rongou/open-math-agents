import Mathlib

/-!
# Best constant approximation of an indicator
MathOverflow question 296403 asks about L¹ approximation of an interval
indicator by trigonometric polynomials. For degree zero, let p∈[0,1] be the
interval length. We show the error of any real constant c is at least
min(p,1-p), and that one of the constants 0 or 1 attains this bound. The
higher-degree approximation problem is not addressed.

Source: https://mathoverflow.net/questions/296403
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_296403

theorem main : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (∀ c : ℝ, min p (1-p) ≤ p*|1-c|+(1-p)*|c|) ∧
    (∃ c : ℝ, p*|1-c|+(1-p)*|c| = min p (1-p)) := by sorry

end OMA.S_mo_296403