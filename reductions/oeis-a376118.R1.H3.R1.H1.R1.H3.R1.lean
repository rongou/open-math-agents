import OMAReductions.R_oeis_a376118_R1_H3_R1_H1_R1

-- Reuses the merged census by @lastguru-net, with its original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a376118.R1.H2.R1.H3.R1.lean

/-!
# Five-symbol prime palindromes up through nineteen digits

The short patterns and the patterns introducing a new center symbol form a
manageable case. The remaining nineteen-digit patterns repeat a symbol at
the center and split by the first occurrence position of that symbol.
-/

namespace OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H3_R1

open OMA.S_oeis_a376118

/-- A shorter word, or one introducing its fifth symbol at the center. -/
def H1 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 5 →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  (p < 10^18 ∨ t.getLastD 0 ∉ t.dropLast) → False

/-- A nineteen-digit word whose center repeats a symbol first seen at position one or two. -/
def H2 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 5 → 10^18 ≤ p →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  t.getLastD 0 ∈ t.dropLast → t.idxOf (t.getLastD 0) < 2 → False

/-- A nineteen-digit word whose center repeats a symbol first seen at positions three through five. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 5 → 10^18 ≤ p →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  t.getLastD 0 ∈ t.dropLast → 2 ≤ t.idxOf (t.getLastD 0) →
  t.idxOf (t.getLastD 0) < 5 → False

/-- A nineteen-digit word whose center repeats a symbol first seen at position six or later. -/
def H4 : Prop := ∀ p : ℕ, IsTerm p → p < 100^10 →
  (Nat.digits 10 p).toFinset.card = 5 → 10^18 ≤ p →
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  t.getLastD 0 ∈ t.dropLast → 5 ≤ t.idxOf (t.getLastD 0) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H3_R1_H1_R1.H3 := by
  intro one two three four p hp hb hc
  let w := Nat.digits 10 p
  let t := w.take ((w.length+1)/2)
  by_cases a : p < 10^18
  · exact one p hp hb hc (Or.inl a)
  by_cases b : t.getLastD 0 ∈ t.dropLast
  · let r := t.idxOf (t.getLastD 0)
    by_cases c : r < 2
    · exact two p hp hb hc (Nat.le_of_not_gt a) b c
    by_cases d : r < 5
    · exact three p hp hb hc (Nat.le_of_not_gt a) b (Nat.le_of_not_gt c) d
    · exact four p hp hb hc (Nat.le_of_not_gt a) b (Nat.le_of_not_gt d)
  · exact one p hp hb hc (Or.inr b)

end OMA.R_oeis_a376118_R1_H3_R1_H1_R1_H3_R1
