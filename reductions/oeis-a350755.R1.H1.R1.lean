import OMAReductions.R_oeis_a350755_R1
import Mathlib

/-!
# Prime lengths and the repunit cofactor

The cofactor s = 9t is forced into one residue class modulo 9.
This follows from a first-order expansion of 10^m modulo 81.
A multiplicative order argument would also restrict p modulo m.
-/

namespace OMA.R_oeis_a350755_R1_H1_R1

/-- For a prime length, every prime factor away from 9 has order m. -/
def H1 : Prop :=
  ∀ m p : ℕ, m.Prime → p.Prime → p ∣ 10 ^ m - 1 → ¬ p ∣ 9 → m ∣ p - 1

/-- Exclude factorizations of the repunit in the forced residue classes. -/
def H2 : Prop :=
  ∀ m p t : ℕ, m.Prime → 5 ≤ m → p.Prime → 1 < t →
    t % 9 = m % 9 → m ∣ p - 1 → 9 * t ∣ p - 1 →
    (10 ^ m - 1) / 9 = p * t → False

section Helpers

private theorem pow_ten_mod81 (n : ℕ) : ∃ a : ℕ, 10 ^ n = 1 + 9 * n + 81 * a := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨n + 10 * a, ?_⟩
    rw [pow_succ, ha]
    ring

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1.H1 := by
  intro ord core m p s k hm hm2 hm3 hp h9 hs hk e eq
  obtain ⟨t, rfl⟩ := h9
  have hm5 : 5 ≤ m := by
    have := hm.two_le
    omega
  have ht : 1 < t := by omega
  have hlarge : 9 < p := by nlinarith [Nat.mul_le_mul_left (9 * t) hk]
  have hp9 : ¬ p ∣ 9 := fun h => (Nat.not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) h)
  have hid : 10 ^ m = 1 + 9 * t + 81 * (t * t * k) := by rw [e, eq]; ring
  have mod9 : t % 9 = m % 9 := by
    obtain ⟨a, mod81⟩ := pow_ten_mod81 m
    omega
  have hd : p ∣ 10 ^ m - 1 := ⟨9 * t, by omega⟩
  have rep : 10 ^ m = 1 + 9 * (p * t) := by rw [e]; ring
  exact core m p t hm hm5 hp ht mod9 (ord m p hm hp hd hp9)
    ⟨k, by omega⟩ (by omega)

end OMA.R_oeis_a350755_R1_H1_R1
