import OMAStatements.S_oeis_a175625
import Mathlib

/-! Disproof: `k = 106106334883 = 2 * 3 * 113 * 131 * 1093 ^ 2 + 1` is a prime term of A175625,
and `1093 ^ 2` divides `k - 1`. Primality is by a Lucas certificate with the primitive root `2`. -/

namespace OMA.D175625

theorem pk : Nat.Prime 106106334883 :=
  lucas_primality _ 2 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ :=
      (Prime.dvd_prod_iff (L := [2, 3, 113, 131, 1093, 1093]) hq.prime).1 hd
    have hr' : r.Prime := by fin_cases hr <;> norm_num
    rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr]
    fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide

theorem me (n e : ℕ) (h : (2 : ZMod n) ^ e = 1) : 2 ^ e ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact h

end OMA.D175625

open OMA.S_oeis_a175625 OMA.D175625 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a175625.main) := by
  intro h
  have t : IsTerm 106106334883 := by
    refine ⟨by norm_num, me _ _ (by reduce_mod_char), ?_⟩
    rw [show 106106334883 - 3 = 106106334880 from rfl,
      show (106106334883 - 1) / 2 = 53053167441 from rfl]
    exact me _ _ (by reduce_mod_char)
  have := (h _ t pk).2 1093 (by norm_num)
  simp at this
