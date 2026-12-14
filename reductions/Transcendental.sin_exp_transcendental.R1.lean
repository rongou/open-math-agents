import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.sin_exp_transcendental.R1 of Open questions on transcendence of numbers — sin exp transcendental
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Complex Exponential Unit-Circle Reduction (`Transcendental.sin_exp_transcendental`)

Reduces transcendence of `Real.sin (Real.exp 1)` to non-vanishing of degree `≥ 2` integer
polynomials at `exp (I * e)`:
- `H1` (provable analytic bound): `0 < Real.exp 1 ∧ Real.exp 1 < Real.pi`.
- `H2` (provable algebraic-trigonometric bridge): for `0 < x < π`, `sin x > 0` forces
  `exp (I * x) ∉ ℚ`, so if no nonzero `P : Polynomial ℤ` of degree `≥ 2` vanishes at `exp (I * x)`,
  then `sin x` is transcendental over `ℚ`.
- `H3` (equivalent open core): no nonzero integer polynomial of degree `≥ 2` vanishes at
  `Complex.exp (Complex.I * (Real.exp 1 : ℂ))`.
-/

namespace OMA.R_Transcendental_sin_exp_transcendental_R1

def H1 : Prop :=
  0 < Real.exp 1 ∧ Real.exp 1 < Real.pi

def H2 : Prop :=
  ∀ (x : ℝ), 0 < x → x < Real.pi →
    (∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree →
      Polynomial.aeval (Complex.exp (Complex.I * (x : ℂ))) P ≠ 0) →
    Transcendental ℚ (Real.sin x)

def H3 : Prop :=
  ∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree →
    Polynomial.aeval (Complex.exp (Complex.I * (Real.exp 1 : ℂ))) P ≠ 0

theorem main : H1 → H2 → H3 → type_of% @Transcendental.sin_exp_transcendental := by
  rintro ⟨hpos, hlt⟩ hbridge hpoly
  change Transcendental ℚ (Real.sin (Real.exp 1))
  exact hbridge (Real.exp 1) hpos hlt hpoly

end OMA.R_Transcendental_sin_exp_transcendental_R1
