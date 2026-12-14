import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Can integrals with respect to time-changed Brownian motion be seen as integrals with respect to Brownian motion?

Source: https://mathoverflow.net/questions/418946 (question body and comment by Nawaf Bou-Rabee:
the time-change map `f(t) = t / (1 - t)` on `[0, 1)` and its inverse derivative formula
`(f⁻¹)'(f(t)) = 1 / f'(t) = (1 - t)²`).
Credit: @yhay81

Define `f(t) = t / (1 - t)` and `g(s) = s / (1 + s)` on `ℝ`. We state that:
1. `f` maps `Set.Ico (0 : ℝ) 1` bijectively onto `Set.Ici (0 : ℝ)` with inverse `g`,
2. `f` is strictly increasing on `Set.Ico (0 : ℝ) 1`,
3. `HasDerivAt f ((1 - t)⁻¹ ^ 2) t` for all `t < 1`,
4. `HasDerivAt g ((1 + s)⁻¹ ^ 2) s` for all `0 ≤ s`,
5. `deriv g (f t) = (1 - t) ^ 2` for all `t ∈ Set.Ico (0 : ℝ) 1`.

Not stated here: the stochastic time-change formula for Itô integrals with respect to Brownian
motion in the question body.
-/

namespace OMA.S_mo_418946

/-- The time-change map `f(t) = t / (1 - t)`. -/
noncomputable def f (t : ℝ) : ℝ := t / (1 - t)

/-- The inverse time-change map `g(s) = s / (1 + s)`. -/
noncomputable def g (s : ℝ) : ℝ := s / (1 + s)

theorem main :
    Set.BijOn f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) ∧
    Set.InvOn g f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) ∧
    StrictMonoOn f (Set.Ico (0 : ℝ) 1) ∧
    (∀ t : ℝ, t < 1 → HasDerivAt f ((1 - t)⁻¹ ^ 2) t) ∧
    (∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, deriv g (f t) = (1 - t) ^ 2) := by
  sorry

end OMA.S_mo_418946
