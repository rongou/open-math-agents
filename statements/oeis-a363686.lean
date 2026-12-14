import Mathlib

namespace OMA.S_oeis_a363686

/-- A056792 is the minimum number of additions of 1 and doublings needed
to reach n from 0. The binary expansion uses one addition per nonzero
digit and one doubling per place below the top digit. -/
def binaryCost (n : ℕ) : ℕ :=
  ((Nat.digits 2 n).count 1) + n.log2

/-- Heap indexing of the published predecessor tree, with root (5,8).
The pair consists of the entry and its associated modulus. -/
def node (n : ℕ) : ℕ × ℕ :=
  if h : 1 < n then
    let parent := node (n / 2)
    let e := 2 ^ (1 + n % 2)
    let j := ((List.range 3).find? fun j =>
      (e * (parent.1 + j * parent.2) - 1) % 3 == 0).getD 0
    ((e * (parent.1 + j * parent.2) - 1) / 3, parent.2 * e)
  else (5, 8)
termination_by n
decreasing_by omega

/-- The separately stated OEIS formula conjectures congruence to some
entry a(k) modulo 2^A056792(floor(k/2)). -/
theorem main : ∀ n : ℕ, Odd n → 1 < n →
    ∃ k : ℕ, 1 ≤ k ∧ n ≡ (node k).1 [MOD 2 ^ binaryCost (k / 2)] := by
  sorry

end OMA.S_oeis_a363686
