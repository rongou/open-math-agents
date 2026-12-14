import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.transcendental_gompertzConstant.R1 of Open questions on transcendence of numbers — transcendental gompertzConstant
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Integral Shift and Sign-Normalization Reduction (`Transcendental.transcendental_gompertzConstant`)

Reduces transcendence of `gompertzConstant = -exp 1 * ∫ t in Ioi 1, exp (-t) / t` via the
substitution `t = u + 1`:
- `H1` (provable via improper Bochner integral translation):
  `gompertzConstant = - ∫ u in Set.Ioi 0, Real.exp (-u) / (u + 1)`.
- `H2` (provable algebraic lemma): transcendence over `ℚ` is preserved under negation.
- `H3` (equivalent open problem): transcendence of the positive Gompertz integral
  `∫ u in Set.Ioi 0, Real.exp (-u) / (u + 1)`.
-/

namespace OMA.R_Transcendental_transcendental_gompertzConstant_R1

def H1 : Prop :=
  gompertzConstant = - ∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1)

def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x → Transcendental ℚ (-x)

def H3 : Prop :=
  Transcendental ℚ (∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1))

theorem main : H1 → H2 → H3 → type_of% @Transcendental.transcendental_gompertzConstant := by
  intro h1 h2 h3
  change Transcendental ℚ gompertzConstant
  rw [h1]
  exact h2 _ h3

end OMA.R_Transcendental_transcendental_gompertzConstant_R1
