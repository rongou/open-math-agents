import OMAStatements.S_oeis_a165686
import Mathlib

-- Problem: oeis-a165686
-- Upstream: https://oeis.org/A165686
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux165686

open PowerSeries OMA.S_oeis_a165686

theorem lift_rec (m : ℕ) :
    liftDimension (m + 4) - liftDimension (m + 3) - liftDimension (m + 1) + liftDimension m
      = if m = 1 then 1 else 0 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m <;> decide
  · unfold liftDimension
    have h1 : 2 < m + 4 := by omega
    have h2 : 2 < m + 3 := by omega
    have h3 : 2 < m + 1 := by omega
    have h4 : 2 < m := by omega
    have h5 : m ≠ 1 := by omega
    simp only [h1, h2, h3, h4, h5, if_true, if_false]
    push_cast
    have ha : (2 * ((m : ℤ) + 4) - 5) / 3 = (2 * ((m : ℤ) + 1) - 5) / 3 + 2 := by omega
    have hb : (2 * ((m : ℤ) + 3) - 5) / 3 = (2 * (m : ℤ) - 5) / 3 + 2 := by omega
    omega

noncomputable def L : PowerSeries ℚ := PowerSeries.mk fun k => (liftDimension k : ℚ)

theorem L_eq : L - X ^ 1 * L - X ^ 3 * L + X ^ 4 * L = (X : PowerSeries ℚ) ^ 5 := by
  ext n
  simp only [map_sub, map_add, coeff_X_pow_mul', L, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [liftDimension]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := lift_rec m
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    have c1 : 1 ≤ m + 4 := by omega
    have c3 : 3 ≤ m + 4 := by omega
    have c4 : 4 ≤ m + 4 := by omega
    simp only [e1, e3, e4, c1, c3, c4, if_true]
    have h2 : ((liftDimension (m + 4) - liftDimension (m + 3) - liftDimension (m + 1)
      + liftDimension m : ℤ) : ℚ) = ((if m = 1 then 1 else 0 : ℤ) : ℚ) := by rw [this]
    push_cast at h2
    rw [h2]
    have : (m + 4 = 5) ↔ m = 1 := by omega
    simp only [this]

end OMA.Aux165686

open PowerSeries OMA.S_oeis_a165686 OMA.Aux165686 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165686.main := by
  have hn : nonliftDimensionSeries = fullDimensionSeries - L := by
    ext k
    simp [nonliftDimensionSeries, L]
  have hc : constantCoeff (denominator : PowerSeries ℚ) ≠ 0 := by
    simp [denominator]
  have hD : denominator * fullDimensionSeries = (X ^ 5 + X ^ 6 - X ^ 11 : PowerSeries ℚ) := by
    unfold fullDimensionSeries
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
  have hL : denominator * L = (1 + X) * (1 - X ^ 5) * (1 - X ^ 6) * (X : PowerSeries ℚ) ^ 5 := by
    unfold denominator
    linear_combination ((1 + X) * (1 - X ^ 5) * (1 - X ^ 6) : PowerSeries ℚ) * L_eq
  rw [hn, mul_sub, hD, hL]
  ring
