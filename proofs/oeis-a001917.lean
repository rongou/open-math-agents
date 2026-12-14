import OMAStatements.S_oeis_a001917

-- First solution: @eliayousf. Previous shorter proof: @claude.
-- A single upper bound on the order modulo 1093² suffices; no exact orders are needed.
open OMA.S_oeis_a001917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001917.main) := by
  intro h
  have hp : Nat.Prime 1093 := by norm_num
  have cast_pow (m e : ℕ) : (2 : ZMod m)^e = 1 ↔ 2^e % m = 1 % m := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_eq_natCast_iff' (2^e) 1 m
  have he := (cast_pow (1093^2) 364).2 (by decide +kernel)
  have ho := orderOf_le_of_pow_eq_one (by decide : 0 < 364) he
  have hz := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) (by decide : 0 < 364)
  have hl : 3279 ≤ (1093^2).totient / orderOf (2 : ZMod (1093^2)) := by
    rw [Nat.le_div_iff_mul_le hz, Nat.totient_prime_pow hp two_pos]
    norm_num
    omega
  have hs := Finset.single_le_sum (fun d _ => Nat.zero_le (d.totient / orderOf (2 : ZMod d)))
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hp.pos 2).ne'⟩,
      one_lt_pow₀ hp.one_lt two_ne_zero⟩)
  rw [← cosets, ← h 1093 2 hp (by decide) (by decide)] at hs
  have hu : primeTerm 1093 ≤ 1092 := Nat.div_le_self _ _
  omega
