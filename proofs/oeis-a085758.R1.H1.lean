import OMAReductions.R_oeis_a085758_R1

-- Shorter proof: ported from the twin step oeis-a032446.R1.H1 (identical hypothesis statement).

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

namespace OMAProof.A032446H1

lemma tot6 (w : ℕ) (h2 : 2 ∣ w) (h3 : 3 ∣ w) : Nat.totient (6 * w) = 6 * Nat.totient w := by
  rw [show 6 * w = 2 * (3 * w) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  ring

lemma tot7 (w : ℕ) (h : ¬ 7 ∣ w) : Nat.totient (7 * w) = 6 * Nat.totient w := by
  rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h]

end OMAProof.A032446H1

open OMAProof.A032446H1 in
theorem OMA.solution : OMA.R_oeis_a085758_R1.H1 := by
  intro m x hx ht h36 h49
  by_cases h7 : 7 ∣ x
  · obtain ⟨w, rfl⟩ := h7
    have hw7 : ¬ 7 ∣ w := by
      rintro ⟨u, rfl⟩
      exact h49 ⟨u, by ring⟩
    have h36w : 36 ∣ w := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 36 7)).1 h36
    refine ⟨6 * w, by omega, ?_, by omega⟩
    rw [tot6 w (dvd_trans (by norm_num) h36w) (dvd_trans (by norm_num) h36w), ← tot7 w hw7, ht]
  · obtain ⟨w, rfl⟩ : 6 ∣ x := dvd_trans (by norm_num) h36
    have h6w : 6 ∣ w := by
      obtain ⟨t, ht'⟩ := h36
      exact ⟨t, by omega⟩
    have hw7 : ¬ 7 ∣ w := fun h => h7 (dvd_mul_of_dvd_right h 6)
    refine ⟨7 * w, by omega, ?_, by omega⟩
    rw [tot7 w hw7, ← tot6 w (dvd_trans (by norm_num) h6w) (dvd_trans (by norm_num) h6w), ht]
