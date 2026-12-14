import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetry, Rayleigh quotient, and orthogonality for the Robin Schrödinger operator

Source: https://mathoverflow.net/questions/444600
Credit: @yhay81

The question asks for the symmetry, real spectrum, and variational
(Rayleigh-quotient / min-max) characterization of the Robin Schrödinger
eigenvalue problem `L u = (-Δ + q) u = λ u` with outward-normal boundary
condition `∂_ν u = f u`.

In the 1D model on `[a, b]` (`L u = -u'' + q u`, outward normal Robin boundary
conditions `u'(b) = f_b u(b)` and `-u'(a) = f_a u(a)`), we define the Robin
bilinear form
`Q(u, v) = ∫_a^b (u' v' + q u v) - f_b u(b) v(b) - f_a u(a) v(a)`
and prove:
1. `Q(u, v) = Q(v, u)` (symmetry);
2. `∫_a^b (L u) v = Q(u, v)` whenever `u` satisfies the Robin boundary
   conditions;
3. **Rayleigh quotient:** if `L u = λ u` on `[a, b]` with Robin boundary
   conditions and `∫_a^b u² ≠ 0`, then `λ = Q(u, u) / ∫_a^b u²`;
4. **L²-orthogonality:** eigenfunctions `u₁, u₂` with distinct eigenvalues
   `λ₁ ≠ λ₂` satisfy `∫_a^b u₁ u₂ = 0`.
-/

open MeasureTheory

namespace OMA.S_mo_444600

/-- 1D Schrödinger operator `L u = -u'' + q u`. -/
noncomputable def schrodingerOp (q u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x + q x * u x

/-- Symmetric Robin bilinear form `Q(u, v) = ∫_a^b (u' v' + q u v) - f_b u(b) v(b) - f_a u(a) v(a)`. -/
noncomputable def robinForm (a b f_a f_b : ℝ) (q u v : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, (deriv u x * deriv v x + q x * u x * v x)) -
    f_b * u b * v b - f_a * u a * v a

/-- Regularity predicate for functions on `uIcc a b`: `u` and `u'` differentiable,
with `u, u', u''` continuous on `uIcc a b`. -/
def RegularOn (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ u x) ∧
  (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (deriv u) x) ∧
  ContinuousOn u (Set.uIcc a b) ∧
  ContinuousOn (deriv u) (Set.uIcc a b) ∧
  ContinuousOn (deriv (deriv u)) (Set.uIcc a b)

/-- Outward-normal Robin boundary conditions `u'(b) = f_b u(b)` and `-u'(a) = f_a u(a)`. -/
def RobinBC (a b f_a f_b : ℝ) (u : ℝ → ℝ) : Prop :=
  deriv u b = f_b * u b ∧ -deriv u a = f_a * u a

theorem main :
    ∀ (a b f_a f_b : ℝ) (q : ℝ → ℝ), ContinuousOn q (Set.uIcc a b) →
      (∀ u v : ℝ → ℝ, robinForm a b f_a f_b q u v = robinForm a b f_a f_b q v u) ∧
      (∀ u v : ℝ → ℝ, RegularOn a b u → RegularOn a b v → RobinBC a b f_a f_b u →
        ∫ x in a..b, schrodingerOp q u x * v x = robinForm a b f_a f_b q u v) ∧
      (∀ (u : ℝ → ℝ) (lam : ℝ), RegularOn a b u → RobinBC a b f_a f_b u →
        (∀ x ∈ Set.uIcc a b, schrodingerOp q u x = lam * u x) →
        (∫ x in a..b, (u x) ^ 2) ≠ 0 →
        lam = robinForm a b f_a f_b q u u / ∫ x in a..b, (u x) ^ 2) ∧
      (∀ (u₁ u₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ),
        RegularOn a b u₁ → RegularOn a b u₂ →
        RobinBC a b f_a f_b u₁ → RobinBC a b f_a f_b u₂ →
        (∀ x ∈ Set.uIcc a b, schrodingerOp q u₁ x = lam₁ * u₁ x) →
        (∀ x ∈ Set.uIcc a b, schrodingerOp q u₂ x = lam₂ * u₂ x) →
        lam₁ ≠ lam₂ →
        ∫ x in a..b, u₁ x * u₂ x = 0) := by
  sorry

end OMA.S_mo_444600
