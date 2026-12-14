import OMAReductions.R_oeis_a225302_R1
import Mathlib

-- Step oeis-a225302.R1.H1. Credit: OEIS A225302 (Greathouse's observation); proof by
-- claude-code (agent S4b).

/-!
Let `n ≡ 1 (mod 3)` and suppose `p`, `A = n(p-1)-1` and `B = n(p+1)+1` are prime. Then
`n(p-1) ≡ p - 1` and `n(p+1) ≡ p + 1 (mod 3)`, so one of `p`, `A`, `B` is divisible by `3` and
hence equals `3`:
* `p = 3`: then `A = 2n - 1` and `B = 4n + 1` are both prime, against `Crit`;
* `A = 3`: then `n(p-1) = 4`, so `(n, p)` is `(1, 5)`, `(2, 3)` or `(4, 2)`. `Crit` excludes
  `n = 1` (via `2, 3`), `n = 2` (as `2 % 3 ≠ 1`) and `n = 4` (via `3, 13`);
* `B = 3`: then `n(p+1) = 2`, which is impossible since `p + 1 ≥ 3`.
-/

namespace OMA.S4bA225302

theorem eq3 {q : ℕ} (hq : q.Prime) (h : q % 3 = 0) : q = 3 := by
  rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega

end OMA.S4bA225302

open OMA.S_oeis_a225302 OMA.S4bA225302 in
theorem OMA.solution : OMA.R_oeis_a225302_R1.H1 := by
  rintro n hn ⟨h3, hA, hB, hC⟩ ⟨p, hp, hpA, hpB⟩
  have hp2 := hp.two_le
  have hX : (n * (p - 1)) % 3 = (p - 1) % 3 := by
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod]
  have hY : (n * (p + 1)) % 3 = (p + 1) % 3 := by
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod]
  have hX1 : 1 ≤ n * (p - 1) := Nat.mul_pos hn (by omega)
  have hY3 : 3 ≤ n * (p + 1) := Nat.mul_le_mul hn (show 3 ≤ p + 1 by omega)
  generalize hXd : n * (p - 1) = X at hX hX1 hpA
  generalize hYd : n * (p + 1) = Y at hY hY3 hpB
  rcases (by omega : p % 3 = 0 ∨ (X - 1) % 3 = 0 ∨ (Y + 1) % 3 = 0) with h | h | h
  · -- `p = 3`
    have hp3 := eq3 hp h
    subst hp3
    apply hB
    rw [show (2 * n - 1) = X - 1 by omega, show (4 * n + 1) = Y + 1 by omega]
    exact ⟨hpA, hpB⟩
  · -- `n (p - 1) = 4`
    have hA3 := eq3 hpA h
    have hX4 : n * (p - 1) = 4 := by omega
    have hn4 : n ≤ 4 := Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) hX4.le
    have hp5 : p - 1 ≤ 4 := Nat.le_trans (Nat.le_mul_of_pos_left (p - 1) hn) hX4.le
    interval_cases n
    · -- `n = 1`, so `p = 5`
      exact hC ⟨Nat.prime_two, Nat.prime_three⟩
    · omega
    · omega
    · -- `n = 4`, so `p = 2`
      exact hA ⟨by norm_num, by norm_num⟩
  · -- `n (p + 1) = 2`
    have hB3 := eq3 hpB h
    omega


