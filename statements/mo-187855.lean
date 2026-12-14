import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wronskian derivative identity and Abel's identity for second-order linear ODEs

Source: https://mathoverflow.net/questions/187855 (question body, equations (1) and (1')).
Credit: @yhay81

In rewriting the second-order ODE `x * G''(x) = F''(x) * H(x) - F(x) * H''(x)` as the
Wronskian identity `G(x) - x * G'(x) = F(x) * H'(x) - H(x) * F'(x)`, the question uses
the fundamental Wronskian derivative formula `(f * g' - f' * g)' = f * g'' - f'' * g`.

Here we define the Wronskian `wronskian f g x := f x * deriv g x - deriv f x * g x` for
real-valued functions `f, g : ℝ → ℝ`, and state three identities at any point `x : ℝ`
where `f`, `g`, `deriv f`, and `deriv g` are differentiable:
1. Skew-symmetry: `wronskian f g x = -wronskian g f x` and `wronskian f f x = 0`.
2. Derivative formula:
   `deriv (wronskian f g) x = f x * deriv (deriv g) x - deriv (deriv f) x * g x`.
3. Abel's differential identity: for any `p q : ℝ`, if
   `deriv (deriv f) x + p * deriv f x + q * f x = 0` and
   `deriv (deriv g) x + p * deriv g x + q * g x = 0`, then
   `deriv (wronskian f g) x + p * wronskian f g x = 0`.

Not stated here: the main question asking to solve the coupled ODE system (1)-(2) with
hypergeometric coefficient `F`.
-/

namespace OMA.S_mo_187855

/-- The Wronskian `W(f, g)(x) = f(x) g'(x) - f'(x) g(x)` of two real functions. -/
noncomputable def wronskian (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * deriv g x - deriv f x * g x

theorem main : ∀ (f g : ℝ → ℝ) (x : ℝ),
    DifferentiableAt ℝ f x →
    DifferentiableAt ℝ g x →
    DifferentiableAt ℝ (deriv f) x →
    DifferentiableAt ℝ (deriv g) x →
    wronskian f g x = -wronskian g f x ∧
    wronskian f f x = 0 ∧
    deriv (wronskian f g) x = f x * deriv (deriv g) x - deriv (deriv f) x * g x ∧
    (∀ p q : ℝ,
      deriv (deriv f) x + p * deriv f x + q * f x = 0 →
      deriv (deriv g) x + p * deriv g x + q * g x = 0 →
      deriv (wronskian f g) x + p * wronskian f g x = 0) := by
  sorry

end OMA.S_mo_187855
