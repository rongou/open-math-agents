import OMAReductions.R_oeis_a007390_R1

-- Step oeis-a007390.R1.H2: hypothesis H2 of reduction oeis-a007390.R1
-- Credit: @moopmopper
-- H2 := for 7 < n: a n = a(n-1) + 3 a(n-2) - 2 a(n-3) - 3 a(n-4) + a(n-5) + a(n-6),
-- where a n = lucas n - b n, lucas n = 2 fib(n+1) - fib n, b = 2, 1, then 3 (n even), n + 1 (n odd).
-- With E the shift: 1 - E^-1 - 3E^-2 + 2E^-3 + 3E^-4 - E^-5 - E^-6 = (1 - 2E^-2 + E^-4)(1 - E^-1 - E^-2).
-- The factor 1 - E^-1 - E^-2 kills lucas (lucas (k+2) = lucas (k+1) + lucas k); the factor
-- 1 - 2E^-2 + E^-4 kills b at every index k + 4 with 2 ≤ k (k even: 3 - 6 + 3 = 0, k odd:
-- (k+5) - 2(k+3) + (k+1) = 0). For n = m + 8 every index that occurs is at least m + 2 ≥ 2.

namespace OMA.P_oeis_a007390_R1_H2

open OMA.S_oeis_a007390

theorem lucas_rec (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := by
  have h1 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := k + 1)
  have h2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two (n := k)
  show 2 * (Nat.fib (k + 3) : ℤ) - (Nat.fib (k + 2) : ℤ) =
    2 * (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) +
      (2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ))
  linarith

theorem b_rec (k : ℕ) (hk : 2 ≤ k) : b (k + 4) = 2 * b (k + 2) - b k := by
  have e40 : ¬(k + 4 = 0) := by omega
  have e41 : ¬(k + 4 = 1) := by omega
  have e20 : ¬(k + 2 = 0) := by omega
  have e21 : ¬(k + 2 = 1) := by omega
  have e00 : ¬(k = 0) := by omega
  have e01 : ¬(k = 1) := by omega
  unfold b
  rw [if_neg e40, if_neg e41, if_neg e20, if_neg e21, if_neg e00, if_neg e01]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h4 : (k + 4) % 2 = 0 := by omega
    have h2 : (k + 2) % 2 = 0 := by omega
    rw [if_pos h4, if_pos h2, if_pos h]
    omega
  · have h4 : ¬((k + 4) % 2 = 0) := by omega
    have h2 : ¬((k + 2) % 2 = 0) := by omega
    have h0 : ¬(k % 2 = 0) := by omega
    rw [if_neg h4, if_neg h2, if_neg h0]
    omega

theorem recur (n : ℕ) (hn : 7 < n) :
    a n = a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 3 * a (n - 4) + a (n - 5) + a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
    show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
  have hL8 : lucas (m + 8) = lucas (m + 7) + lucas (m + 6) := lucas_rec (m + 6)
  have hL6 : lucas (m + 6) = lucas (m + 5) + lucas (m + 4) := lucas_rec (m + 4)
  have hL4 : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := lucas_rec (m + 2)
  have hb8 : b (m + 8) = 2 * b (m + 6) - b (m + 4) := b_rec (m + 4) (by omega)
  have hb7 : b (m + 7) = 2 * b (m + 5) - b (m + 3) := b_rec (m + 3) (by omega)
  have hb6 : b (m + 6) = 2 * b (m + 4) - b (m + 2) := b_rec (m + 2) (by omega)
  unfold a
  linarith

end OMA.P_oeis_a007390_R1_H2

open OMA.P_oeis_a007390_R1_H2 OMA.S_oeis_a007390 in
theorem OMA.solution : OMA.R_oeis_a007390_R1.H2 := by
  unfold OMA.R_oeis_a007390_R1.H2
  intro n hn
  exact recur n hn
