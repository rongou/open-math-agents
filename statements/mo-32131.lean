import Mathlib

/-!
# Algebraic Dirichlet series and beyond

Source: https://mathoverflow.net/questions/32131
Credit: @marcusbuffett

Use one formal variable for each prime. By unique factorization, the
monomial with exponent vector e represents the Dirichlet term for the
integer whose prime exponents are e. The formal zeta series has every
coefficient equal to one. It can serve as the proposed algebraic variable:
there is a derivation with respect to which its powers differentiate as
ordinary powers, and its formal square root supplies an algebraic example.
-/

namespace OMA.S_mo_32131

abbrev Prime := {p : ℕ // p.Prime}
abbrev Series := MvPowerSeries Prime ℚ

def zeta : Series := fun _ ↦ 1

theorem main :
    ∃ (D : Derivation ℚ Series Series) (f : Series),
      (∀ k : ℕ, D (zeta ^ k) = (k : Series) * zeta ^ (k - 1)) ∧
      MvPowerSeries.constantCoeff f = 1 ∧ f ^ 2 = zeta ∧
      2 * f * D f = 1 := by
  sorry

end OMA.S_mo_32131
