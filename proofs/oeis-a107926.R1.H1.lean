import OMAReductions.R_oeis_a107926_R1
import Mathlib

/-!
# oeis-a107926.R1.H1: the residue argument mod 3

Both `c - i` and `c + i` are primes at least 5, so neither is divisible by 3. If 3 does not divide
`i`, then 3 must divide `c` (otherwise one of `c ∓ i` is a multiple of 3); if 3 divides `i`, then 3
cannot divide `c`. Finally `6 ∣ 2 * c` holds exactly when `3 ∣ c`.
-/

namespace A107926F

lemma not_three_dvd {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h
  have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3 with rfl
  omega

end A107926F

theorem OMA.solution : OMA.R_oeis_a107926_R1.H1 := by
  intro i c hic h5 hp hq
  have a := A107926F.not_three_dvd hp h5
  have b := A107926F.not_three_dvd hq (by omega)
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hi' : i % 3 ≠ 0 := fun h => hi (Nat.dvd_of_mod_eq_zero h)
    have hc : c % 3 = 0 := by
      rcases (by omega : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2) with h | h | h <;>
      rcases (by omega : i % 3 = 1 ∨ i % 3 = 2) with h' | h' <;> omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hc
    exact ⟨k, by rw [hk]; ring⟩
  · have hi' : i % 3 = 0 := Nat.mod_eq_zero_of_dvd hi
    rintro ⟨k, hk⟩
    have hc : c = 3 * k := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
      rw [hk]
      ring
    omega
