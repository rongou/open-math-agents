import OMAReductions.R_oeis_a265166_R1
import Mathlib.NumberTheory.Fermat

/-!
# `H2`: a Mersenne prime `M = 2 ^ n - 1` with `n ≡ 3 (mod 4)` is coprime to `5 ^ n - 1`

As `M` is prime, it is enough to refute `M ∣ 5 ^ n - 1`. Since `5 % 4 = 1` and `M ≠ 2`, quadratic
reciprocity says that `5` is a square modulo `M` if and only if `M` is a square modulo `5`.

* `M` is not a square modulo `5`: `2 ^ 4 = 1` there, so `2 ^ n = 2 ^ (n % 4) = 2 ^ 3` and
  `M = 2 ^ 3 - 1 = 2`, which is not a square.
* If `M ∣ 5 ^ n - 1`, then `5 ^ n = 1` modulo `M`. As `n` is odd, `5 = 5 ^ (n + 1)` is the square of
  `5 ^ (n / 2 + 1)` modulo `M`.

(`Mathlib.NumberTheory.Fermat` re-exports the quadratic reciprocity law.)
-/

open ZMod

theorem OMA.solution : OMA.R_oeis_a265166_R1.H2 := λ n a p ↦
  p.coprime_iff_not_dvd.2 λ h ↦
    mt (@exists_sq_eq_prime_iff_of_mod_four_eq_one 5 _ ⟨by decide⟩ ⟨p⟩ rfl (by cases n <;> lia)).2
      (by
        simp [@pow_eq_pow_mod (ZMod 5) _ 2 4 n rfl, a]
        decide)
      ⟨5 ^ (n / 2 + 1), by
        simp [← natCast_eq_zero_iff] at h
        grind [pow_mul', n.even_or_odd']⟩
