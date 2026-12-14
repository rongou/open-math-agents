import Mathlib

namespace OMA.S_mo_199843

/-- The dimension of the Birman-Murakami-Wenzl algebra C_n(l, m) equals the number of
Brauer n-diagrams, i.e., fixed-point-free involutions on 2n vertices, which is
(2n - 1)!! = ∏ i ∈ Finset.range n, (2 * i + 1). -/
theorem main : ∀ n : ℕ,
    Nat.card {f : Equiv.Perm (Fin (2 * n)) // Function.Involutive f ∧ ∀ x, f x ≠ x} =
      ∏ i ∈ Finset.range n, (2 * i + 1) := by
  sorry

end OMA.S_mo_199843
