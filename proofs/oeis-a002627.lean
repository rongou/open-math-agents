import OMAStatements.S_oeis_a002627

-- First proof: @landvaluetaxfan. Statement: @Nealanio.
-- Use the natural-number invariant n! + F(n) = n*a(n) + 1.
open OMA.S_oeis_a002627 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  let F (n : ℕ) := ∑ k ∈ Icc 1 n, (n.factorial / k.factorial) * a k
  have hF (n : ℕ) : F (n+1) = (n+1)*F n + a (n+1) := by
    dsimp [F]
    rw [sum_Icc_succ_top (by omega), Nat.div_self (Nat.factorial_pos _), one_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (mem_Icc.mp hk).2), mul_assoc]
  have inv (n : ℕ) : n.factorial + F n = n*a n+1 := by
    induction n with
    | zero => simp [F,a]
    | succ n ih =>
      rw [Nat.factorial_succ, hF, ← add_assoc, ← mul_add, ih, a]
      ring
  constructor
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [show m+2-1=m+1 by omega, show m+2-2=m by omega]
    simp only [a]
    push_cast
    ring
  · intro n
    change a (n+1) = a n + n.factorial + F n
    rw [add_assoc, inv, a]
    ring
