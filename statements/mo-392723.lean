import Mathlib

/-!
# MathOverflow 392723: Sum of variables uniformly distributed on a circle: a cyclic property

Source: https://mathoverflow.net/questions/392723
Credit: @YevhenDiachenko0

For positive reals `a_1, ..., a_n, b`, `W(b; a_1, ..., a_n)` is the probability that
`|a_1 U_1 + ... + a_n U_n| < b`, where `U_1, ..., U_n` are independent and uniform on the unit
circle. The post asks for a direct proof of Weyl's identity
`W(a_0; a_1, ..., a_n) + W(a_1; a_2, ..., a_n, a_0) + ... + W(a_n; a_0, ..., a_{n-1}) = 1`.
Conventions: `U_i = exp(2 pi i t_i)` with `t_1, ..., t_n` independent and uniform on `(0,1]`
(product of Lebesgue measure on `(0,1]`); the `j`-th summand is `W(a_j; a_{j+1}, ..., a_{j+n})`
with indices mod `n+1` (addition in `Fin (n+1)`). The statement settles the identity for every
`n` and every choice of positive lengths: it holds exactly unless `n = 1` and `a_0 = a_1`
(then both summands are `P(a_1 < a_1) = 0`). In particular it holds for all `n >= 2`.
-/

namespace OMA.S_mo_392723

open MeasureTheory Complex

/-- The uniform distribution of an angle parameter `t` on `(0,1]`; the corresponding unit vector
is `exp (2 pi i t)`, uniformly distributed on the unit circle. -/
noncomputable def angle : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- `W b a` is the probability that `‖a_1 U_1 + ... + a_n U_n‖ < b`, where `U_i = exp (2 pi i t_i)`
and `t_1, ..., t_n` are independent and uniform on `(0,1]`. -/
noncomputable def W {n : ℕ} (b : ℝ) (a : Fin n → ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin n => angle)
    {t : Fin n → ℝ | ‖∑ i, (a i : ℂ) * exp (2 * Real.pi * t i * I)‖ < b}).toReal

/-- Weyl's cyclic identity, with the exact set of exceptions: the sum of the `n+1` cyclic terms
equals `1` if and only if we are not in the degenerate case `n = 1`, `a_0 = a_1`. -/
theorem main : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
    ((∑ j : Fin (n + 1), W (a j) (fun i : Fin n => a (j + i.succ))) = 1 ↔
      ¬ (n = 1 ∧ a 0 = a 1)) := by
  sorry

end OMA.S_mo_392723
