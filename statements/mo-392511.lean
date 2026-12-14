import Mathlib
/-! # Do cohomologically Kähler classes extend to Kähler classes?
https://mathoverflow.net/questions/392511

We test the proposed implication on smooth families of marked complex two-tori.
In period coordinates a marking `P t` sends the standard Gaussian integer lattice
of `V` onto the period lattice at `t`. The family is the quotient of `disc × V`
by translations by these holomorphically varying periods. Real invertibility
gives a smooth product trivialization in the marking, so projection is proper
and the central divisor is smooth. In these coordinates a constant alternating
form on the marked real space represents the same transported cohomology class
on each fibre. The Kähler cone in these coordinates consists exactly of the
positive (1,1) forms: averaging any Kähler representative over translations
preserves its class, type and positivity, and invariant forms inject into
cohomology (their coefficients are their periods on coordinate 2-tori).
-/
namespace OMA.S_mo_392511
abbrev V := ℂ × ℂ
abbrev Frame := V ≃ₗ[ℝ] V
abbrev Form := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def KahlerAt (P : Frame) (w : Form) : Prop :=
  (∀ x y : V, w (P.symm (Complex.I • x)) (P.symm (Complex.I • y)) = w (P.symm x) (P.symm y)) ∧
  (∀ x : V, x ≠ 0 → 0 < w (P.symm x) (P.symm (Complex.I • x)))

theorem main : ∀ P : ℂ → Frame,
    (∀ x : V, DifferentiableOn ℂ (fun t => P t x) (Metric.ball 0 1)) →
    ∀ w : Form, (∀ x, w x x = 0) → KahlerAt (P 0) w →
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r → ‖t‖ < 1 → KahlerAt (P t) w := by sorry
end OMA.S_mo_392511
