import OMAReductions.R_mo_234468_R1
import Mathlib

/-!
The least `n` with `X ^ 2 + 1 ∣ ∑_{d ∣ n} X ^ d` is `3`.

For `n = 3` the divisor polynomial is `X + X ^ 3 = (X ^ 2 + 1) * X`. For `n = 1` and `n = 2` it is `X` and
`X + X ^ 2`; evaluating at `i ∈ ℂ`, a root of `X ^ 2 + 1`, gives `i` and `i - 1`, both nonzero, so
`X ^ 2 + 1` divides neither; `n = 0` is excluded.
-/

open Polynomial OMA.S_mo_234468

theorem OMA.solution : OMA.R_mo_234468_R1.H2 := by
  unfold OMA.R_mo_234468_R1.H2
  refine ⟨⟨by norm_num, X, ?_⟩, ?_⟩
  · rw [divisorPolynomial, show Nat.divisors 3 = {1, 3} from by decide]
    simp
    ring
  · rintro n ⟨hn, hdvd⟩
    by_contra h
    have hI := map_dvd (aeval Complex.I) hdvd
    have hroot : aeval Complex.I (X ^ 2 ^ 1 + 1 : ℚ[X]) = 0 := by simp
    rw [hroot, zero_dvd_iff] at hI
    interval_cases n
    · rw [divisorPolynomial, Nat.divisors_one, Finset.sum_singleton] at hI
      simp at hI
    · rw [divisorPolynomial, show Nat.divisors 2 = {1, 2} from by decide] at hI
      simp [Complex.ext_iff] at hI
