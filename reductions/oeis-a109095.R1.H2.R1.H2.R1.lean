import OMAReductions.R_oeis_a109095_R1_H2_R1

/-!
# A109095: isolate the two shortest nontrivial blocks

After cancelling `b!`, a solution with `N = b + 2` gives the equation
`a! = (b + 1) * (b + 2)`, while one with `N = b + 3` gives
`a! = (b + 1) * (b + 2) * (b + 3)`.
Thus the two shortest block lengths are independent elementary Diophantine
questions; the second contains the known exceptional solution `10! = 6! * 7!`.
Only blocks of length at least four remain in `H3`.  The prime-free hypothesis
is omitted there because it already follows from the factorial equation.
-/

namespace OMA.R_oeis_a109095_R1_H2_R1_H2_R1

/-- A block of two consecutive integers greater than `b` is never `a!`
when `2 ≤ a ≤ b`. -/
def H1 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    Nat.factorial a = (b + 1) * (b + 2) → False

/-- For a block of three consecutive integers, the only possible value
of `b` is the one in `10! = 6! * 7!`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    Nat.factorial a = (b + 1) * (b + 2) * (b + 3) → b = 7

/-- The remaining case: a block containing at least four consecutive integers. -/
def H3 : Prop :=
  ∀ N a b : ℕ, 2 ≤ a → a < N → 2 ≤ b → b < N →
    Nat.factorial N = Nat.factorial a * Nat.factorial b → a ≤ b →
    b + 4 ≤ N → N < 2 * b →
    N = 10 ∨ ∃ x : ℕ, N = Nat.factorial x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a109095_R1_H2_R1.H2 := by
  intro h1 h2 h3 N a b ha haN hb hbN hf hab hbN2 hN2b hp
  by_cases hN : N = b + 2
  · exfalso
    apply h1 a b ha hab
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b)
    calc
      Nat.factorial a * Nat.factorial b = Nat.factorial N := hf.symm
      _ = Nat.factorial (b + 2) := by rw [hN]
      _ = ((b + 1) * (b + 2)) * Nat.factorial b := by
        simp [Nat.factorial_succ]
        ring
  by_cases hN' : N = b + 3
  · left
    have hb7 : b = 7 := by
      apply h2 a b ha hab
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b)
      calc
        Nat.factorial a * Nat.factorial b = Nat.factorial N := hf.symm
        _ = Nat.factorial (b + 3) := by rw [hN']
        _ = ((b + 1) * (b + 2) * (b + 3)) * Nat.factorial b := by
          simp [Nat.factorial_succ]
          ring
    omega
  exact h3 N a b ha haN hb hbN hf hab (by omega) hN2b

end OMA.R_oeis_a109095_R1_H2_R1_H2_R1
