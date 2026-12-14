import OMAReductions.R_oeis_a387947_R2_H2_R1

-- Every even `n + 2` in `(102, 3002]` is `r + s` with primes `s < r`, so the hypothesis of `H1` is never met.
-- The kernel finds `s` and checks that `r = n + 2 - s` is coprime to `55!` (one `gcd`);
-- since `r < 55 * 55`, every `m` with `2 ≤ m ≤ √r` divides `55!`, so `r` is prime.
set_option maxRecDepth 9999 in
open Nat in
theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R1.H1 := by
  intro n a b c d
  obtain ⟨s, -, h, g, e⟩ := (by decide +kernel : ∀ n ≤ 3000, 100 < n → Even n → ∃ s < 104, s.Prime ∧
    (n + 2 - s).Coprime 55 ! ∧ s < n + 2 - s) n d a b
  refine (c ⟨n + 2 - s, s, prime_def_le_sqrt.2 ⟨by omega, λ m i j k ↦ ?_⟩, h, e, by omega⟩).elim
  have := eq_one_of_dvd_coprimes g k (dvd_factorial (by omega) (j.trans_lt (sqrt_lt.2 (by omega))).le)
  omega
