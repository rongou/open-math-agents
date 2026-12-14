import OMAStatements.S_oeis_a306570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a306570.main := by
  rintro n k i ⟨-, h⟩
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  have l : n + 1 ≤ k := by
    by_contra! c
    rw [Nat.mod_eq_of_lt ((Nat.pow_le_pow_right (by simp) (by omega)).trans_lt
      (Nat.pow_lt_pow_left (by simp) (by omega) : 5 ^ n < 10 ^ n))] at h
    exact (Nat.lt_pow_self (by simp)).ne' h
  have f j : 5 ^ (k + 10 ^ n * j) ≡ 5 ^ k [MOD 10 ^ (n + 1)] := by
    rw [show 10 = 2 * 5 by rfl, mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (.pow _ _ (by decide))]
    have e := (Nat.ModEq.pow_totient (Nat.Coprime.pow_right (n + 1) (by decide : Nat.Coprime 5 2))).pow (5 ^ n * j)
    rw [Nat.totient_prime_pow_succ Nat.prime_two, ← pow_mul, one_pow] at e
    refine ⟨by rw [pow_add 5, mul_pow, mul_assoc]; simpa using e.mul_left (5 ^ k), ?_⟩
    have d i (_ : k ≤ i) : 5 ^ i ≡ 0 [MOD 5 ^ (n + 1)] := Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow _ (by omega))
    exact (d _ (by omega)).trans (d _ le_rfl).symm
  have q : 5 ^ k % 10 ^ (n + 1) = k + 10 ^ n * (5 ^ k % 10 ^ (n + 1) / 10 ^ n) := by
    conv_lhs => rw [← Nat.mod_add_div (_ % _) (10 ^ n), Nat.mod_mod_of_dvd _ ⟨10, pow_succ ..⟩, h]
  have g := f (5 ^ k % 10 ^ (n + 1) / 10 ^ n)
  rwa [← q] at g
