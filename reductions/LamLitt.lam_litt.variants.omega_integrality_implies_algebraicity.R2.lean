import FormalConjectures.LittProblems.«1»

/-! Reduction of the denominator-support implication to polynomial systems. -/

-- Reduction LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R2 of Lam--Litt conjecture — omega integrality implies algebraicity
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2

open LamLitt (IsCoeffIntegralAdjointInvNat IsSolutionOfAlgebraicODE omegaIntegral omegaSuperlinear)

/-- The denominator-support implication for first-order autonomous polynomial systems. -/
def H1 : Prop :=
  ∀ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ),
    (∀ i : Fin d, PowerSeries.derivative ℚ (y i) = MvPolynomial.aeval y (P i)) →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      (∀ i : Fin d, omegaIntegral ω (fun j => PowerSeries.coeff j (y i))) →
      ∀ i : Fin d, ∃ N : ℕ, IsCoeffIntegralAdjointInvNat (y i) N

/-- Lift a regular rational ODE solution to a polynomial system while retaining
the superlinear initial integrality of all coordinates. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      omegaIntegral ω (fun j => PowerSeries.coeff j f) →
      ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
        (i : Fin d) (η : Nat.Primes → ℤ),
        y i = f ∧
        (∀ j : Fin d, PowerSeries.derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
        omegaSuperlinear η ∧
        ∀ j : Fin d, omegaIntegral η (fun k => PowerSeries.coeff k (y j))

theorem main : H1 → H2 → type_of% @LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity := by
  intro systems lift n f g solves ω integral
  obtain ⟨d, y, P, i, η, coordinate, equation, grows, initial⟩ :=
    lift n f g solves ω integral.1 integral.2
  rw [← coordinate]
  exact systems d y P equation η grows initial i

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2
