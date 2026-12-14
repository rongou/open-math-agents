import OMAReductions.R_oeis_a339817_R1
import Mathlib

/-- A non-squarefree `n > 1` has a prime `p` with `p ^ 2 ∣ n`, so `p` divides `n`, `φ n` and
hence `n - 1`, which is impossible. -/
theorem OMA.solution : OMA.R_oeis_a339817_R1.H1 := fun n y hn hsq hy => by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have h1 := Nat.totient_dvd_of_dvd hpp
  rw [← sq, Nat.totient_prime_pow hp two_pos] at h1
  have hp1 : p ∣ n - 1 := hy ▸ (((dvd_pow_self p (by norm_num)).mul_right _).trans h1).mul_left y
  have : p ∣ n - (n - 1) := Nat.dvd_sub ((Dvd.intro_left _ rfl).trans hpp) hp1
  rw [show n - (n - 1) = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)
