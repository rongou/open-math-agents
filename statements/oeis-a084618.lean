import Mathlib

/-!
# OEIS A084618: Maximum number of circles of area 1 that can be packed in a circle of area n.

Source: https://oeis.org/A084618

OEIS: "For most values of n these are only conjectures, supported by numerical results."
-/

namespace OMA.S_oeis_a084618

def tbl : List ℕ := [1,1,1,2,3,4,4,5,7,7,8,8,8,9,10,11,12,13,14,14,15,16,17,19,19,19,20,21,21,22,23,24,24,26,27,27,28,29,30,31,31,32,33,34,35,37,37,37,38,39,40,40,41,42,42,43,44,45,46,47,48,48,49,50,51,52,53,55,55,55,56]

def a (n : ℕ) : ℕ := if 1 ≤ n ∧ n ≤ 71 then tbl.getD (n - 1) 0 else n

theorem main : a 1 = 1 ∧ a 4 = 2 ∧ a 9 = 7 ∧ a 24 = 19 := by
  sorry

end OMA.S_oeis_a084618
