import OMAReductions.R_oeis_a086892_R1

/-!
# `gcd(2^n - 1, 3^n - 1) = 1` when `2^n - 1` is a Mersenne prime with odd `n ≥ 3`

Let `M = 2 ^ n - 1`, a prime. The claim is that `M` does not divide `3 ^ n - 1`, that is,
`3 ^ n ≠ 1` in `ZMod M`. By quadratic reciprocity (`legendreSym_mersenne_three`), `3` is not a
square modulo `M`. If `3 ^ n = 1`, then `3 = 3 ^ (n + 1)`, a square because `n + 1` is even.
-/

theorem OMA.solution : OMA.R_oeis_a086892_R1.H2 := fun n h o p ↦ by
  simp [p.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
  grind [o.add_one.isSquare_pow (3 : ZMod (2 ^ n - 1)),
    (@legendreSym.eq_neg_one_iff _ ⟨p⟩).1 (@legendreSym_mersenne_three n ⟨p⟩ h o)]
