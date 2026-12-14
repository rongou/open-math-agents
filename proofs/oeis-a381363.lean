import OMAStatements.S_oeis_a381363
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset PowerSeries

namespace OMA.P_oeis_a381363

/-- The proof only uses that every summand has the shape `(1 + X) * (A + 1) * B n`. Writing
`c r` for the coefficients of `A + 1`, the identity reads `c (r + 1) + c r = 2 * S r`. First every
`c r` is even (`c 0 = 2`); then each `S r` is even, so `c (r + 1) + c r ≡ 0 (mod 4)` and
`c r ≡ 2 (mod 4)` for all `r`. -/
theorem key (A : PowerSeries ℤ) (B : ℕ → PowerSeries ℤ) (hA0 : constantCoeff A = 1)
    (hEq : ∀ r : ℕ, coeff r ((1 + X) * (A + 1)) =
      (if r = 0 then 2 else 0) + 2 * ∑ n ∈ Icc 1 r, coeff r ((1 + X) * (A + 1) * B n))
    (r : ℕ) (hr : 0 < r) : coeff r A % 4 = 2 := by
  have h1 (m : ℕ) : coeff (m + 1) (A + 1) + coeff m (A + 1) =
      2 * ∑ n ∈ Icc 1 (m + 1), coeff (m + 1) ((1 + X) * (A + 1) * B n) := by
    simpa [add_mul, coeff_succ_X_mul] using hEq (m + 1)
  have h0 : coeff 0 (A + 1) = 2 := by simp [hA0]
  have heven (r : ℕ) : 2 ∣ coeff r (A + 1) := by
    induction r with
    | zero => rw [h0]
    | succ m ih => have := h1 m; omega
  have hmod4 (r : ℕ) : coeff r (A + 1) % 4 = 2 := by
    induction r with
    | zero => rw [h0]; rfl
    | succ m ih =>
      have h2 : 2 ∣ ∑ n ∈ Icc 1 (m + 1), coeff (m + 1) ((1 + X) * (A + 1) * B n) :=
        dvd_sum fun n _ => by
          rw [mul_comm (1 + X), mul_assoc, coeff_mul]
          exact dvd_sum fun p _ => (heven p.1).mul_right _
      have := h1 m
      omega
  simpa [hr.ne'] using hmod4 r

end OMA.P_oeis_a381363

theorem OMA.solution : type_of% @OMA.S_oeis_a381363.main :=
  fun A h0 hE => OMA.P_oeis_a381363.key A _ h0 hE

