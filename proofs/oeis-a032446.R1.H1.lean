import OMAReductions.R_oeis_a032446_R1

/-!
# oeis-a032446.R1.H1: a multiple of 36 not divisible by 49 is not the only totient preimage

Key identities: if `6 ∣ w` then `phi(6 w) = 2 phi(3 w) = 6 phi(w)` (multiplying by a prime that
already divides the number multiplies phi by that prime), and if `7 ∤ w` then
`phi(7 w) = 6 phi(w)`.

* If `7 ∤ x`, write `x = 6 w`; then `6 ∣ w` and `7 ∤ w`, so `y = 7 w` has
  `phi(y) = 6 phi(w) = phi(x)` and `y ≠ x`.
* If `7 ∣ x` (but `49 ∤ x`), write `x = 7 w`; then `7 ∤ w` and `36 ∣ w`, so `y = 6 w` has
  `phi(y) = 6 phi(w) = phi(x)` and `y ≠ x`.
-/

lemma a (w : ℕ) (c : 2 ∣ w) (d : 3 ∣ w) : Nat.totient (6 * w) = 6 * Nat.totient w := by
  rw [show 6 * w = 2 * (3 * w) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right c 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three d]
  ring

lemma b (w : ℕ) (h : ¬ 7 ∣ w) : Nat.totient (7 * w) = 6 * Nat.totient w := by
  rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h]


theorem OMA.solution : OMA.R_oeis_a032446_R1.H1 := by
  intro m x e f g h
  by_cases i : 7 ∣ x
  · obtain ⟨w, rfl⟩ := i
    have j : ¬ 7 ∣ w := by
      rintro ⟨u, rfl⟩
      exact h ⟨u, by ring⟩
    have k : 36 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 36 7)).1 g
    refine ⟨6 * w, by omega, ?_, by omega⟩
    rw [a w (dvd_trans (by norm_num) k) (dvd_trans (by norm_num) k), ← b w j, f]
  · obtain ⟨w, rfl⟩ : 6 ∣ x := dvd_trans (by norm_num) g
    have l : 6 ∣ w := by
      obtain ⟨t, m⟩ := g
      exact ⟨t, by omega⟩
    have j : ¬ 7 ∣ w := fun h => i (dvd_mul_of_dvd_right h 6)
    refine ⟨7 * w, by omega, ?_, by omega⟩
    rw [b w j, ← a w (dvd_trans (by norm_num) l) (dvd_trans (by norm_num) l), f]

