import Mathlib.Computability.Language
import Mathlib.Algebra.Ring.Parity

/-!
# Exact characterization of the regular language R₀ = (10 + 00)*

Source: https://mathoverflow.net/questions/143629
Credit: @yhay81

The question discusses Adelman and Manders's D-complete regular language
`R₀ = (10 + 00)*` and its logical encoding via bounded universal
quantification over even-indexed positions (1-indexed), i.e., every second
bit is `0`.

This formalizes that exact characterization of `R₀ = (10 + 00)*` over the
binary alphabet `Bool` (`false = 0`, `true = 1`): a word `w : List Bool` lies
in `R₀` if and only if `w` has even length and every odd-indexed entry
`w[2 * k + 1]` (0-indexed) is `false`. (This formalizes the language
characterization stated in the question body, not the open Diophantine
complexity question `D = NP`.)
-/

namespace OMA.S_mo_143629

/-- The two-word generating language `{10, 00}` over `Bool` (`false = 0`, `true = 1`). -/
def baseLang : Language Bool :=
  {[true, false], [false, false]}

/-- The regular language `R₀ = (10 + 00)*`. -/
def R0 : Language Bool :=
  KStar.kstar baseLang

theorem main :
    ∀ w : List Bool,
      w ∈ R0 ↔ Even w.length ∧ ∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false := by
  sorry

end OMA.S_mo_143629
