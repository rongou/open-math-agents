import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sturm–Liouville Operator, Whittaker–Hill Equivalence, and Spectral Gap (MO 324278)

Formalization of the spectral theory of the Neumann Sturm–Liouville operator
`L_h f(x) = -f''(x) + h * sin(x) * f'(x)` on `[-π, π]` with weight
`w_h(x) = exp(h * cos(x))`:

1. **Self-Adjointness & Dirichlet Energy**: For `C^2` functions with Neumann
   boundary conditions `f'(-π) = f'(π) = 0`, integration by parts yields
   `∫_{-π}^{π} (L_h f)(x) g(x) w_h(x) dx = ∫_{-π}^{π} f'(x) g'(x) w_h(x) dx`.
2. **Unitary Equivalence to Schrödinger & Whittaker–Hill Operators**:
   The Liouville transformation `g(x) = exp((h/2) cos x) f(x)` is an `L^2`
   isometry intertwining `L_h` with the Schrödinger operator
   `H_h g(x) = -g''(x) + (h/4)(h sin^2 x - 2 cos x) g(x)`, and rescaling
   `y = x / 2` transforms `4 H_h - h^2/2` into the Whittaker–Hill operator
   `-u''(y) - ((h^2/2) cos(4y) + 2h cos(2y)) u(y)`.
3. **Exact Ground State**: `L_h 1 = 0`, `H_h(exp((h/2) cos x)) = 0`, and
   `exp((h/2) cos(2y))` is a ground-state eigenfunction of `4 H_h - h^2/2`
   with eigenvalue `-h^2/2`.
4. **Explicit Positive Spectral Gap Lower Bound**: For `h ≥ 0` and any `C^2`
   function `f` with Neumann boundary conditions orthogonal to constants in
   `L^2([-π, π], w_h dx)`, the Poincaré–Holley–Stroock inequality gives
   `(exp(-2h) / π^2) ∫ f^2 w_h ≤ ∫ (L_h f) f w_h`, so every nonzero Neumann
   eigenvalue `λ` of `L_h` satisfies `λ ≥ exp(-2h) / π^2 > 0`.
5. **Partition Function Positivity & Bessel Moment Identity**:
   `∫_{-π}^{π} w_h(x) dx > 0` and
   `∫_{-π}^{π} cos(x) w_h(x) dx = h ∫_{-π}^{π} sin^2(x) w_h(x) dx`.
-/

namespace OMA.S_mo_324278

/-- Unnormalized weight `w_h(x) = exp(h * cos x)` on `[-π, π]`. -/
noncomputable def slWeight (h x : ℝ) : ℝ :=
  Real.exp (h * Real.cos x)

/-- Sturm–Liouville differential operator `L_h f(x) = -f''(x) + h * sin x * f'(x)`. -/
noncomputable def slOp (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x + h * Real.sin x * deriv f x

/-- Unitarily equivalent Schrödinger operator
`H_h g(x) = -g''(x) + (h/4)(h * sin^2 x - 2 * cos x) g(x)`. -/
noncomputable def schrodingerOp (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv g) x + (h / 4) * (h * (Real.sin x) ^ 2 - 2 * Real.cos x) * g x

/-- Rescaled Whittaker–Hill operator `4 H_h - h^2 / 2` in the variable `y = x / 2`. -/
noncomputable def whittakerHillOp (h : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  -deriv (deriv u) y - ((h ^ 2 / 2) * Real.cos (4 * y) + 2 * h * Real.cos (2 * y)) * u y

/-- Liouville unitary transformation `f ↦ (x ↦ exp((h/2) * cos x) * f x)`. -/
noncomputable def liouvilleMap (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp ((h / 2) * Real.cos x) * f x

/--
**Main Theorem (MO 324278 / Sturm–Liouville Operator, Whittaker–Hill Equivalence & Spectral Gap)**:
For every parameter `h : ℝ`:
1. **Self-Adjointness & Dirichlet Form**: For `C^2` functions `f, g` with
   `f'(-π) = f'(π) = 0`, `∫_{-π}^{π} (L_h f)(x) g(x) w_h(x) dx = ∫_{-π}^{π} f'(x) g'(x) w_h(x) dx`.
2. **Unitary Equivalence & Whittaker–Hill Form**: `liouvilleMap h` intertwines
   `L_h` with `schrodingerOp h`, preserves the `L^2` norm on `[-π, π]`, and
   rescaling `y = x / 2` identifies `4 H_h - h^2/2` with `whittakerHillOp h`.
3. **Ground State**: `1`, `exp((h/2) cos x)`, and `exp((h/2) cos(2y))` are exact
   ground-state eigenfunctions of `L_h` (eigenvalue `0`), `H_h` (eigenvalue `0`),
   and `whittakerHillOp h` (eigenvalue `-h^2/2`).
4. **Explicit Spectral Gap Bound**: For `h ≥ 0`, every `C^2` Neumann function `f`
   orthogonal to `1` in `L^2([-π, π], w_h dx)` satisfies
   `(exp(-2h) / π^2) * ∫ f^2 w_h ≤ ∫ (L_h f) f w_h`, whence every Neumann
   eigenvalue `λ` with nonzero `f` orthogonal to `1` obeys `λ ≥ exp(-2h) / π^2 > 0`.
5. **Partition Function & Bessel Moment Identity**: `∫_{-π}^{π} w_h(x) dx > 0`
   and `∫_{-π}^{π} cos(x) w_h(x) dx = h * ∫_{-π}^{π} sin^2(x) w_h(x) dx`.
-/
theorem main :
    ∀ h : ℝ,
      (∀ (f f' f'' g g' : ℝ → ℝ),
        (∀ x, HasDerivAt f (f' x) x) →
        (∀ x, HasDerivAt f' (f'' x) x) →
        (∀ x, HasDerivAt g (g' x) x) →
        Continuous f'' →
        Continuous g' →
        f' (-Real.pi) = 0 →
        f' Real.pi = 0 →
        (∫ x in (-Real.pi)..Real.pi, slOp h f x * g x * slWeight h x) =
          ∫ x in (-Real.pi)..Real.pi, f' x * g' x * slWeight h x) ∧
      (∀ (f f' f'' : ℝ → ℝ),
        (∀ x, HasDerivAt f (f' x) x) →
        (∀ x, HasDerivAt f' (f'' x) x) →
        (∀ x, schrodingerOp h (liouvilleMap h f) x =
          Real.exp ((h / 2) * Real.cos x) * slOp h f x) ∧
        (Continuous f →
          (∫ x in (-Real.pi)..Real.pi, (liouvilleMap h f x) ^ 2) =
            ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x)) ∧
      (∀ (g g' g'' : ℝ → ℝ),
        (∀ x, HasDerivAt g (g' x) x) →
        (∀ x, HasDerivAt g' (g'' x) x) →
        ∀ y, 4 * schrodingerOp h g (2 * y) - (h ^ 2 / 2) * g (2 * y) =
          whittakerHillOp h (fun t => g (2 * t)) y) ∧
      ((∀ x, slOp h (fun _ => 1) x = 0) ∧
       (∀ x, schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) x = 0) ∧
       (∀ y, whittakerHillOp h (fun t => Real.exp ((h / 2) * Real.cos (2 * t))) y =
         -(h ^ 2 / 2) * Real.exp ((h / 2) * Real.cos (2 * y)))) ∧
      (0 ≤ h →
        0 < Real.exp (-2 * h) / Real.pi ^ 2 ∧
        ∀ (f f' f'' : ℝ → ℝ),
          (∀ x, HasDerivAt f (f' x) x) →
          (∀ x, HasDerivAt f' (f'' x) x) →
          Continuous f'' →
          f' (-Real.pi) = 0 →
          f' Real.pi = 0 →
          (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0 →
          ((Real.exp (-2 * h) / Real.pi ^ 2) *
            (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) ≤
            ∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) ∧
          (∀ (lam : ℝ),
            (∀ x, slOp h f x = lam * f x) →
            0 < (∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x) →
            Real.exp (-2 * h) / Real.pi ^ 2 ≤ lam)) ∧
      (0 < (∫ x in (-Real.pi)..Real.pi, slWeight h x) ∧
       (∫ x in (-Real.pi)..Real.pi, Real.cos x * slWeight h x) =
         h * (∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * slWeight h x)) := by
  sorry

end OMA.S_mo_324278
