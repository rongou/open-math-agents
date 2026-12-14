import Mathlib

/-!
# Width of the peaks in a Dyck's path

Source: https://mathoverflow.net/questions/417221
Credit: @marcusbuffett

A marked matching pair of width 2(m+1) isolates an interior Dyck word of
semilength m. Deleting the pair and its interior leaves a Dyck word of
semilength n and a choice of one of its 2n+1 gaps. Thus the total number of
such matching pairs in words of semilength n+m+1 is
(2n+1) times the product of the two Catalan numbers.
-/

namespace OMA.S_mo_417221

structure Marked (n m : ℕ) where
  before : List DyckStep
  inside : {v : DyckWord // v.semilength = m}
  after : List DyckStep
  valid : ∃ w : DyckWord, w.toList = before ++ inside.val.nest.toList ++ after
  length_outside : before.length + after.length = 2 * n

theorem main : ∀ n m : ℕ, Nat.card (Marked n m) = (2 * n + 1) * catalan n * catalan m := by
  sorry

end OMA.S_mo_417221
