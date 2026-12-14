import OMAReductions.R_OeisA87207_conjecture_R1_H2_R1

-- Reduction OeisA87207.conjecture.R1.H2.R1.H1.R1 of step OeisA87207.conjecture.R1.H2.R1.H1
-- Credit: @charlesbreeze

namespace OMA.R_OeisA87207_conjecture_R1_H2_R1_H1_R1

open OeisA87207

private def Reaches (n : ℕ) : Prop := ∃ k : ℕ, (a^[k]) n = 0

private def checkOrbit (cap : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n = 0)
  | fuel + 1, n =>
    if n.primeFactors.card ≤ 1 then true
    else if n.primeFactors ⊆ Finset.range (cap + 1) then checkOrbit cap fuel (a n)
    else false

private def checked (cap fuel c : ℕ) : Bool :=
  decide (c ≠ 0) && checkOrbit cap fuel c && checkOrbit cap fuel (2 * c)

private def radical (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, p

private def recognized (c : ℕ) : Bool := checked 53 6 (radical c)

/-- The two explicit trajectories at the boundary gap d = 5. -/
def H1 : Prop := Reaches 33 ∧ Reaches 66

/-- The original conditional claim for all larger gaps. -/
def H2 : Prop := ∀ d : ℕ, 5 < d → recognized (1 + 2 ^ d) = false →
  Reaches (1 + 2 ^ d) ∧ Reaches (2 * (1 + 2 ^ d))

theorem main : H1 → H2 → OMA.R_OeisA87207_conjecture_R1_H2_R1.H1 := by
  intro hsmall hlarge d hd hrecognized
  by_cases h5 : d = 5
  · subst d
    change Reaches 33 ∧ Reaches 66
    exact hsmall
  · exact hlarge d (by omega) hrecognized

end OMA.R_OeisA87207_conjecture_R1_H2_R1_H1_R1
