import Mathlib
/-! # A mysterious number related to Hasse-Weil L-function of elliptic curve
https://mathoverflow.net/questions/324153

Coefficient form of the scaling equation, writing the nonnegative rational b as m/d.
-/
namespace OMA.S_mo_324153

theorem main : ∀ (p f m d : ℕ), p.Prime → 0 < f → 0 < d →
    ∀ (P Q : Polynomial ℤ), (∃ i, ¬ (p : ℤ) ∣ Q.coeff i) →
    (∀ i : ℕ, let q : ℝ := (p : ℝ)^f; q ^ ((P.natDegree : ℝ)/2) * (P.coeff i : ℝ) =
                   q ^ ((m : ℝ)/d) * q^i * (Q.coeff i : ℝ)) →
    IsLeast {y : ℚ | ∃ i : ℕ, P.coeff i ≠ 0 ∧
      y = (P.natDegree : ℚ)/2 - i + (padicValInt p (P.coeff i) : ℚ)/f}
      ((m : ℚ)/d) := by sorry

end OMA.S_mo_324153
