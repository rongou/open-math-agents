import OMAReductions.R_mo_234468_R1
import Mathlib

/-!
The least `n` with `X + 1 ∣ ∑_{d ∣ n} X ^ d` is `2`.

For `n = 2` the divisor polynomial is `X + X ^ 2 = (X + 1) * X`. For `n = 1` it is `X`, which takes the
value `-1 ≠ 0` at the root `-1` of `X + 1`, so `X + 1` does not divide it; `n = 0` is excluded.
-/

open Polynomial OMA.S_mo_234468

theorem OMA.solution : OMA.R_mo_234468_R1.H1 := by
  unfold OMA.R_mo_234468_R1.H1
  refine ⟨⟨by norm_num, X, ?_⟩, ?_⟩
  · rw [divisorPolynomial, show Nat.divisors 2 = {1, 2} from by decide]
    simp
    ring
  · rintro n ⟨hn, hdvd⟩
    by_contra h
    obtain rfl : n = 1 := by omega
    rw [divisorPolynomial, Nat.divisors_one, Finset.sum_singleton] at hdvd
    have h1 := Polynomial.eval_dvd (x := (-1 : ℚ)) hdvd
    norm_num at h1
