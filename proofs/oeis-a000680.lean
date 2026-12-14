import OMAStatements.S_oeis_a000680

-- First solution: @Solfanbtc. Previous shorter proofs: @ppleskov, @umarsxlim.
-- Statement: @Heart-galaxy.
-- Use the factorial valuation formula and a unit factorial residue.
open OMA.S_oeis_a000680 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000680.main := fun n hn => by
  have d : 2^n ∣ (2*n).factorial := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), Nat.factorization_factorial_mul Nat.prime_two]
    omega
  have c := Nat.coprime_two_right.2 (odd_two_mul_add_one n)
  have u : IsUnit (2 : ZMod (2*n+1)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 _).2 c.symm
  rw [← (c.pow_right n).dvd_mul_left, mul_add, a, Nat.mul_div_cancel' d, ← pow_add, ← two_mul, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    have v := (u.pow (2*n)).neg
    rw [← eq_neg_iff_add_eq_zero.mpr h] at v
    have l := (Nat.coprime_factorial_iff (by omega : 2*n+1 ≠ 1)).1 ((ZMod.isUnit_iff_coprime _ _).1 v).symm
    have := Nat.minFac_le (show 0 < 2*n+1 by omega)
    exact Nat.prime_def_minFac.2 ⟨by omega, by omega⟩
  · intro hp
    have := Fact.mk hp
    have w := ZMod.wilsons_lemma (2*n+1)
    have f := ZMod.pow_card_sub_one_eq_one (p := 2*n+1) (a := 2) u.ne_zero
    simp only [Nat.add_sub_cancel] at w f
    rw [w,f]
    ring
