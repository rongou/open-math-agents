import OMAStatements.S_opg_special_primes

-- Original proof by @cclyles. Use divisibility of the exact quotient directly.
theorem OMA.solution : type_of% @OMA.S_opg_special_primes.main := by
  intro p q _ hq hqp
  have hd := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hqp.symm
  rw [← Nat.dvd_div_iff_mul_dvd hd, orderOf_dvd_iff_pow_eq_one,
    ← ZMod.natCast_eq_natCast_iff]
  simp
