import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a376118.R1.H2.R1.H2.R1.lean

/-!
# Three- and four-symbol prime palindromes below 10^20

There are 57,746 equality patterns in these two alphabets. The three-symbol
case forms one class. For four symbols, the position of the fourth first
occurrence in the outside-to-center word gives three disjoint cases. These
have roughly comparable cardinalities and can be verified independently by
prime-pair certificates. The digit predicates below count the first five or
seven positions, truncated at the center digit.
-/

namespace OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a376118

/-- The three-symbol alphabet. -/
def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 3 → False

/-- Four symbols, with all four already seen in the first five positions. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 4 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  4 ≤ (t.take 5).toFinset.card → False

/-- Four symbols, with the fourth first seen in positions six or seven. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 4 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  (t.take 5).toFinset.card < 4 → 4 ≤ (t.take 7).toFinset.card → False

/-- Four symbols, with the fourth first seen after position seven. -/
def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 4 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  (t.take 7).toFinset.card < 4 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H3_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ h₄ p hp hb h3 h4
  by_cases h : (Nat.digits 10 p).toFinset.card = 3
  · exact h₁ p hp hb h
  have card : (Nat.digits 10 p).toFinset.card = 4 := by omega
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  by_cases e : 4 ≤ (t.take 5).toFinset.card
  · exact h₂ p hp hb card e
  by_cases l : 4 ≤ (t.take 7).toFinset.card
  · exact h₃ p hp hb card (Nat.lt_of_not_ge e) l
  · exact h₄ p hp hb card (Nat.lt_of_not_ge l)

end OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H2_R1
