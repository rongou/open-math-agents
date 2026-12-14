import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hermite Series Representations of the Riemann Zeta Function via the Inverse
Weierstrass Transform (MO-16456)

We formalize the exact analytic properties and convergence obstructions behind
the formal Hermite series expansions of `ζ(s)` obtained by inverting the
Weierstrass transform termwise:

1. **Physicists' Hermite polynomials `H_m(x)`**: Exact derivative identity
   `H'_{m+1}(x) = 2(m + 1) H_m(x)`, second-order Hermite differential equation,
   and exact origin values `H_{2k+1}(0) = 0`, `H_{2k}(0) = (-1)^k (2k)! / k!`.
2. **Inverse Weierstrass generating function & termwise Dirichlet expansion**:
   `∑_{m=0}^∞ (z^m / m!) H_m(x) = exp(2 x z - z^2)` for all `x ∈ ℝ, z ∈ ℂ`,
   yielding the exact termwise identity for `(n + 1)^{-σ - i x}` in the
   problem statement.
3. **Absolute convergence of every fixed-degree coefficient**: For every
   `σ ≥ 0` (including the critical line `σ = 1/2`) and every fixed `m ∈ ℕ`,
   the inner Dirichlet coefficient series over `n` converges absolutely thanks
   to the Gaussian damping factor `exp(-(ln(n+1))^2 / 4)`.
4. **Failure of absolute Fubini interchange on the critical line vs validity
   for `σ ≥ 2`**: At `x = 0`, the inner `ℓ^1`-norm sum over `m` cancels the
   Gaussian damping factor exactly, yielding `∑_m ‖critTerm σ 0 n m‖ = (n+1)^{-σ}`.
   Consequently, the double sum is not absolutely summable on the critical line
   `σ = 1/2` (where `∑ (n+1)^{-1/2} = ∞`), whereas it is absolutely summable
   for `σ ≥ 2`.
5. **Superpolynomial growth in the real-axis Hasse expansion**: The positive
   Gaussian factor `exp((ln(k+1))^2 / 4)` appearing in the Hasse-based Hermite
   expansion dominates `(k+1)^d` for every polynomial degree `d ∈ ℕ`.
-/

namespace OMA.S_mo_16456

/-- Physicists' Hermite polynomials `H_0(x) = 1`, `H_1(x) = 2x`,
`H_{m+2}(x) = 2x H_{m+1}(x) - 2(m+1) H_m(x)`. -/
def hermitePoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | m + 2, x => 2 * x * hermitePoly (m + 1) x - 2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x

/-- The `(n, m)` summand in the formal Hermite expansion of `(n + 1)^{-σ - i x}`:
`exp(-σ ln(n+1) - (ln(n+1))^2 / 4) * (-i ln(n+1) / 2)^m * H_m(x) / m!`. -/
noncomputable def critTerm (sigma x : ℝ) (n m : ℕ) : ℂ :=
  ((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) - (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
    (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m) *
    ((hermitePoly m x / (Nat.factorial m : ℝ) : ℝ) : ℂ)

theorem main :
    (∀ (m : ℕ) (x : ℝ),
      HasDerivAt (hermitePoly (m + 1)) (2 * ((m + 1 : ℕ) : ℝ) * hermitePoly m x) x ∧
      4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * hermitePoly m x -
        2 * x * (2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 1) x) +
        2 * ((m + 2 : ℕ) : ℝ) * hermitePoly (m + 2) x = 0) ∧
    (∀ k : ℕ,
      hermitePoly (2 * k + 1) 0 = 0 ∧
      hermitePoly (2 * k) 0 =
        (-1 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ))) ∧
    ((∀ (x : ℝ) (z : ℂ),
        HasSum (fun m : ℕ => (z ^ m / (Nat.factorial m : ℂ)) * (hermitePoly m x : ℂ))
          (Complex.exp (2 * (x : ℂ) * z - z ^ 2))) ∧
      (∀ (sigma x : ℝ) (n : ℕ),
        HasSum (fun m : ℕ => critTerm sigma x n m)
          (Complex.exp
            (-(sigma : ℂ) * (Real.log (n + 1 : ℝ) : ℂ) -
              Complex.I * (x : ℂ) * (Real.log (n + 1 : ℝ) : ℂ))))) ∧
    (∀ (sigma : ℝ) (m : ℕ), 0 ≤ sigma →
      Summable (fun n : ℕ =>
        ‖((Real.exp (-(sigma * Real.log (n + 1 : ℝ)) -
            (Real.log (n + 1 : ℝ)) ^ 2 / 4) : ℝ) : ℂ) *
          (((-Complex.I * (Real.log (n + 1 : ℝ) : ℂ)) / 2) ^ m)‖)) ∧
    ((∀ (sigma : ℝ) (n : ℕ),
        HasSum (fun m : ℕ => ‖critTerm sigma 0 n m‖)
          (Real.exp (-(sigma * Real.log (n + 1 : ℝ))))) ∧
      ¬ Summable (fun n : ℕ => ∑' m : ℕ, ‖critTerm (1 / 2) 0 n m‖) ∧
      (∀ sigma : ℝ, 2 ≤ sigma →
        Summable (fun n : ℕ => ∑' m : ℕ, ‖critTerm sigma 0 n m‖))) ∧
    (∀ d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ((k + 1 : ℝ) ^ d) < Real.exp ((Real.log (k + 1 : ℝ)) ^ 2 / 4)) := by
  sorry

end OMA.S_mo_16456
