import Mathlib

/-!
# Word complexity of the prime indicator

Source: https://oeis.org/A280417

Start at the first positive integer and count every occurring block,
including blocks that occur only finitely often. The prime indicator is not eventually periodic, so
Morse–Hedlund gives the lower bound. For the entropy bound, fix a
finite set of small primes. For starts larger than those primes, 1's
can only occur in admissible residue classes modulo their product.
The density of these classes can be made arbitrarily small.
-/

namespace OMA.S_oeis_a280417

def block (n start : ℕ) : Fin n → Bool :=
  fun i => decide (Nat.Prime (start + 1 + i.val))

noncomputable def complexity (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Bool // ∃ start : ℕ, block n start = w}

theorem main :
    complexity 0 = 1 ∧ complexity 4 = 9 ∧
    (∀ n : ℕ, n + 1 ≤ complexity n) ∧
    Filter.Tendsto
      (fun n : ℕ => Real.log (complexity n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a280417
