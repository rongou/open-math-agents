import Mathlib

/-!
# Von Neumann's inequality up to a constant on the polydisc

Sources: https://mathoverflow.net/questions/461473 and
https://doi.org/10.1007/s00208-024-03040-2.
The constant may depend on the number of contractions. The inequality
is for all complex polynomials, with no homogeneity restriction.
-/

namespace OMA.S_mo_461473

open scoped BigOperators

universe u

noncomputable def evalOperators {n : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin n → H →L[ℂ] H) (p : MvPolynomial (Fin n) ℂ) : H →L[ℂ] H :=
  ∑ m ∈ p.support, p.coeff m • (List.ofFn fun i : Fin n => T i ^ m i).prod

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ∀ T : Fin n → H →L[ℂ] H, (∀ i, ‖T i‖ ≤ 1) →
          (∀ i j, Commute (T i) (T j)) →
          ∀ p : MvPolynomial (Fin n) ℂ,
            ‖evalOperators T p‖ ≤ C *
              sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖} := by
  sorry

end OMA.S_mo_461473
