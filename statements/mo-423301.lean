import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Classical solutions of the half-line Fokker-Planck PDE satisfy the very weak formulation

Source: https://mathoverflow.net/questions/423301

The asker studies the very weak formulation `(*)` of the half-line Fokker-Planck equation:
`∫_0^∞ f(x) (p(t, x) - ρ(x)) dx = ∫_0^t ∫_0^∞ (b(s, x) f'(x) + (σ(s, x)² / 2) f''(x)) p(s, x) dx ds`
for all `t ≥ 0` and test functions `f ∈ C_b²(ℝ_+)` with `f(0) = 0`, and asks about its relation
to classical solutions of
`∂_t p = (1/2) ∂_{xx}(σ² p) - ∂_x(b p)`, `p(0, ·) = ρ`, `p(·, 0) = 0`.

This statement formalizes the classical-to-very-weak implication on `[0, R]` (for classical
solutions vanishing with `∂_x(σ² p)` at the outer boundary `R`): using the boundary conditions
`f(0) = 0`, `p(s, 0) = 0`, `p(s, R) = 0`, and `∂_x(σ² p)(s, R) = 0`, two-fold spatial
integration by parts eliminates all boundary terms and converts `∫_0^R f ∂_t p dx` into
`∫_0^R (b f' + (σ² / 2) f'') p dx`; applying the Fundamental Theorem of Calculus and Fubini's
theorem in time then yields the exact very weak identity `(*)`.

Credit: @yhay81

Not stated: uniqueness of very weak solutions or the converse regularity theorem (minimal
conditions under which a very weak solution is classical).
-/

namespace OMA.S_mo_423301

theorem main :
    ∀ (R t : ℝ) (p p_t b σ q_x q_xx bp_x : ℝ → ℝ → ℝ) (ρ f f' f'' : ℝ → ℝ),
      0 ≤ R → 0 ≤ t →
      f 0 = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) R, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) R, HasDerivAt f' (f'' x) x) →
      ContinuousOn f' (Set.Icc (0 : ℝ) R) →
      ContinuousOn f'' (Set.Icc (0 : ℝ) R) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) R,
        HasDerivAt (fun r => p r x) (p_t s x) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) R,
        HasDerivAt (fun y => (σ s y) ^ 2 * p s y) (q_x s x) x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) R,
        HasDerivAt (fun y => q_x s y) (q_xx s x) x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) R,
        HasDerivAt (fun y => b s y * p s y) (bp_x s x) x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ContinuousOn (q_x s) (Set.Icc (0 : ℝ) R)) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ContinuousOn (q_xx s) (Set.Icc (0 : ℝ) R)) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ContinuousOn (bp_x s) (Set.Icc (0 : ℝ) R)) →
      ContinuousOn (fun z : ℝ × ℝ => p_t z.1 z.2) (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) R) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) R,
        p_t s x = (1 / 2 : ℝ) * q_xx s x - bp_x s x) →
      (∀ x ∈ Set.Icc (0 : ℝ) R, p 0 x = ρ x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, p s 0 = 0 ∧ p s R = 0 ∧ q_x s R = 0) →
      (∫ x in (0 : ℝ)..R, f x * (p t x - ρ x)) =
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..R,
          (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x := by
  sorry

end OMA.S_mo_423301
