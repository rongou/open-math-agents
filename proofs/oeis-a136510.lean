import OMAStatements.S_oeis_a136510
import Mathlib

-- Problem: oeis-a136510, for every n > 0 some power n^k with k > 1 contains the binary
-- expansion of n as a block of consecutive digits.
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
--
-- Write n = 2^a m with m odd and let L be the number of binary digits of m. With
-- e = phi(2^L), Euler gives m^(e+1) = m + 2^L q, so the binary digits of m^(e+1) start (from
-- the low end) with those of m. Then n^(e+1) = 2^(a(e+1)) m^(e+1) has the digits: a(e+1)
-- zeros, the digits of m, the digits of q, which contains a zeros followed by the digits of m.

theorem OMA.solution : type_of% @OMA.S_oeis_a136510.main := by
  intro n hn
  refine ⟨_, Nat.sInf_mem ?_, fun k hk => Nat.sInf_le hk⟩
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  set e := Nat.totient (2 ^ (Nat.digits 2 m).length)
  have h1 := (Nat.ModEq.pow_totient ((Nat.coprime_two_right.mpr hm).pow_right (Nat.digits 2 m).length)).mul_right m
  rw [one_mul, ← pow_succ] at h1
  have hle := Nat.le_self_pow (n := e + 1) (by omega) m
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp h1.symm
  refine ⟨e + 1, Nat.succ_lt_succ (Nat.totient_pos.mpr (by positivity)), List.replicate (a * e) 0,
    Nat.digits 2 q, ?_⟩
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by norm_num) hm.pos,
    Nat.digits_base_pow_mul (by norm_num) (pow_pos hm.pos _), show m ^ (e + 1) = m + 2 ^ (Nat.digits 2 m).length * q by omega,
    ← Nat.digits_append_digits (by norm_num), Nat.mul_succ, List.replicate_add]
  simp only [List.append_assoc]
