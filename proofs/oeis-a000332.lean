import OMAStatements.S_oeis_a000332
import Mathlib.Tactic

open PowerSeries Filter
open scoped BigOperators Topology WithPiTopology

/-! The finite digit products telescope after multiplication by `1 - X`.
Raising that identity to the fifth power lets us use the inverse unit directly. -/

-- First solve: @treybeathard-jpg (#10696).
-- Previous shorter proof: @titoreinaldo (#44160).
theorem OMA.solution : type_of% @OMA.S_oeis_a000332.main := by
  intro b hb
  let F (N : ℕ) : PowerSeries ℤ :=
    ∏ i ∈ Finset.range N, ∑ j ∈ Finset.range b, (X : PowerSeries ℤ) ^ (j * b^i)
  have hF (N : ℕ) : (1 - X) * F N = 1 - X^(b^N) := by
    induction N with
    | zero => simp [F]
    | succ N ih =>
      rw [show F (N+1) = F N * _ from Finset.prod_range_succ _ N, ← mul_assoc, ih]
      simpa only [mul_comm, ← pow_mul, ← Nat.pow_succ, ← Nat.pow_succ'] using
        geom_sum_mul_neg ((X : PowerSeries ℤ)^(b^N)) b
  let U := invOneSubPow ℤ 5
  have hpow (N : ℕ) : F N^5 = U.val * (1 - X^(b^N))^5 := by
    rw [← hF, mul_pow, ← mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow ℤ 5]
    simp [U]
  have hzero : Tendsto (fun N : ℕ => (X : PowerSeries ℤ)^(b^N)) atTop (𝓝 0) :=
    (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hb)
  simp_rw [Finset.prod_pow]
  change Tendsto (fun N => X * F N^5) atTop _
  simp_rw [hpow]
  simpa using (((hzero.const_sub 1).pow 5).const_mul U.val).const_mul X
