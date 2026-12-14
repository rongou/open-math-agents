import OMAStatements.S_oeis_a351410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a351410.main := by
  rintro n k i ⟨c, h⟩
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  obtain rfl | i := i.eq_or_lt
  · interval_cases k <;> simp at h
  have l : n + 1 ≤ k := by
    by_contra! c
    rw [Nat.mod_eq_of_lt ((Nat.pow_le_pow_right (by simp) (by omega)).trans_lt
      (Nat.pow_lt_pow_left (by simp) (by omega) : 8 ^ n < 10 ^ n))] at h
    exact (Nat.lt_pow_self (by simp)).ne' h
  have f j : 8 ^ (k + 10 ^ n * j) ≡ 8 ^ k [MOD 10 ^ (n + 1)] := by
    rw [show 10 = 2 * 5 by rfl, mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (.pow _ _ (by decide))]
    have e := (Nat.ModEq.pow_totient (Nat.Coprime.pow_right (n + 1) (by decide : Nat.Coprime 8 5))).pow (2 ^ (n - 2) * j)
    rw [Nat.totient_prime_pow_succ Nat.prime_five, ← pow_mul, one_pow] at e
    have d i (_ : k ≤ i) : 8 ^ i ≡ 0 [MOD 2 ^ (n + 1)] := by
      rw [Nat.modEq_zero_iff_dvd, show 8 = 2 ^ 3 by rfl, ← pow_mul]
      exact pow_dvd_pow _ (by omega)
    refine ⟨(d _ (by omega)).trans (d _ le_rfl).symm, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' i
    rw [show (2 * 5) ^ (m + 2) * j = 5 ^ (m + 2) * (5 - 1) * (2 ^ m * j) by rw [mul_pow]; ring, pow_add 8]
    simpa using e.mul_left (8 ^ k)
  have q : 8 ^ k % 10 ^ (n + 1) = k + 10 ^ n * (8 ^ k % 10 ^ (n + 1) / 10 ^ n) := by
    conv_lhs => rw [← Nat.mod_add_div (_ % _) (10 ^ n), Nat.mod_mod_of_dvd _ ⟨10, pow_succ ..⟩, h]
  have g := f (8 ^ k % 10 ^ (n + 1) / 10 ^ n)
  rwa [← q] at g
