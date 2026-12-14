import OMAStatements.S_oeis_a136746
open Finset

-- Credit: @LordMike. Shortened from the proof by @agchua.
namespace R
open OMA.S_oeis_a136746
def T : Finset ℕ := {1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28}

theorem low : 17 ≤ A003003 28 := by
  have : ∀ a ∈ T, ∀ d ∈ range 10, 0 < d → a + d ∈ T → a + 2 * d ∈ T → a + 3 * d ∉ T := by
    decide
  have b : ∀ x ∈ T, x ≤ 28 := by decide
  unfold A003003
  classical
  exact (show T.card = 17 by decide) ▸ le_sup (f := card) (mem_filter.2
    ⟨mem_powerset.2 fun x h ↦ mem_Icc.2 ⟨by revert x; decide, b x h⟩,
      fun ⟨a, d, hd, h0, h1, h2, h3⟩ ↦ this a h0 d (mem_range.2 (by linarith [b _ h3])) hd h1 h2 h3⟩)
end R

open OMA.S_oeis_a136746 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a136746.main := by
  intro H
  have e : (X + 1) * (X - 1) ^ 2 = (X ^ 3 - X ^ 2 - X + 1 : PowerSeries ℚ) := by ring
  rw [e] at H
  -- The reciprocal of (1-X)(1-X^2) has coefficient k/2+1 at degree k.
  -- Extract degree 27 after convolution with that reciprocal.
  have E := congrArg (fun (P : PowerSeries ℚ) =>
    ∑ n ∈ range 28, (((29-n)/2 : ℕ) : ℚ) * coeff n P) H
  norm_num [sum_range_succ, mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, coeff_X] at E
  have l : (17 : ℚ) ≤ A003003 28 := mod_cast R.low
  linarith
