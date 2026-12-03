import Mathlib
/-!
# The displayed divisor average need not be a square indicator
The question suggests that ψ(m,n) is the indicator of quadratic residues
modulo m. For m=9 and n=2, its stated divisor average is 1/2, whereas 2
is not a square modulo 9. Here ω(m) counts distinct prime divisors.
Source: https://mathoverflow.net/questions/301315
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_301315

def psi (m n : ℕ) : ℚ :=
  (∑ d ∈ m.divisors, (jacobiSym n d : ℚ)) / 2 ^ m.primeFactors.card

theorem main : psi 9 2 = 1/2 ∧ ¬ ∃ x : ZMod 9, x^2 = 2 := by sorry
end OMA.S_mo_301315