import Mathlib

/-!
# Cardinality of the rank-two FFLV critical points

Xin Fang and Gleb Koshevoy, *Lusztig polytopes and FFLV polytopes*,
Section 5.3, cardinality of C(a,b) in the proof of Proposition 5.2.
https://arxiv.org/abs/2002.11999

In the positive-root coordinates α₁, α₁+α₂, α₂, the three rank-two Dyck
path inequalities give the bounds below. The critical points are the
lattice points where the first and last coordinates agree.
-/

namespace OMA.S_arxiv_2002_11999

def criticalPoints (a b : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | p.1 ≤ a ∧ p.2.2 ≤ b ∧ p.1 + p.2.1 + p.2.2 ≤ a + b ∧ p.1 = p.2.2}

theorem main : ∀ a b : ℕ, (criticalPoints a b).ncard = (a + 1) * (b + 1) := by
  sorry

end OMA.S_arxiv_2002_11999
