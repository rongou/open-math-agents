import Mathlib

/-!
# Question about the function $\zeta(s) \pm \dfrac{1}{\zeta(1-s)}$

Source: https://mathoverflow.net/questions/114714
Credit: @bufoproover

Let ζ be the Riemann zeta function and let |·| denote the complex modulus.
The critical strip is the open strip 0 < Re(s) < 1, with no restriction on
Im(s). A zero of either expression is counted only where ζ(1 − s) ≠ 0, so
that the reciprocal is defined.

The first conjecture is that every zero of |ζ(s) − 1/ζ(1 − s)| in the
critical strip lies on the critical line Re(s) = 1/2.

The second conjecture is that for every real σ with 0 < σ < 1 and σ ≠ 1/2,
there is at least one zero of |ζ(s) + 1/ζ(1 − s)| − 2 with Re(s) = σ.
The parenthetical claim that all zeros of this second expression in the
strip lie off the critical line is stated separately: existence on every
off-line vertical line does not itself exclude zeros on the critical line.
-/

namespace OMA.S_mo_114714

def Claim : Prop :=
    (∀ s : ℂ, s.re ∈ Set.Ioo (0 : ℝ) 1 → riemannZeta (1 - s) ≠ 0 →
      ‖riemannZeta s - 1 / riemannZeta (1 - s)‖ = 0 → s.re = 1 / 2) ∧
    (∀ σ : ℝ, σ ∈ Set.Ioo (0 : ℝ) 1 → σ ≠ 1 / 2 →
      ∃ s : ℂ, s.re = σ ∧ riemannZeta (1 - s) ≠ 0 ∧
        ‖riemannZeta s + 1 / riemannZeta (1 - s)‖ - 2 = 0) ∧
    (∀ s : ℂ, s.re ∈ Set.Ioo (0 : ℝ) 1 → riemannZeta (1 - s) ≠ 0 →
      ‖riemannZeta s + 1 / riemannZeta (1 - s)‖ - 2 = 0 → s.re ≠ 1 / 2)


theorem main : Claim := by
  sorry

end OMA.S_mo_114714
