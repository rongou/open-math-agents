import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a376118.R1.H2.R1.H4.R1.lean

/-!
# At least six symbols in a prime palindrome below 10^20

The six-symbol case is split by whether the center introduces a symbol or
matches the outermost digit. All larger alphabets form the third class.
-/

namespace OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1

open OMA.S_oeis_a376118

/-- Exactly six symbols, with a new center symbol or a matching outermost digit. -/
def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 6 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  (t.getLastD 0 ∉ t.dropLast ∨ t.getLastD 0 = t.headD 0) → False

/-- Exactly six symbols, with the center repeating a different earlier symbol. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 6 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  t.getLastD 0 ∈ t.dropLast → t.getLastD 0 ≠ t.headD 0 → False

/-- Seven or more symbols. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  7 ≤ (Nat.digits 10 p).toFinset.card → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1_H3_R1_H1_R1.H4 := by
  intro one two three p hp hb hc
  by_cases e : (Nat.digits 10 p).toFinset.card = 6
  · let w := Nat.digits 10 p
    let t := w.take ((w.length+1)/2)
    by_cases a : t.getLastD 0 ∈ t.dropLast
    · by_cases b : t.getLastD 0 = t.headD 0
      · exact one p hp hb e (Or.inr b)
      · exact two p hp hb e a b
    · exact one p hp hb e (Or.inl a)
  · exact three p hp hb (by omega)

end OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H4_R1
