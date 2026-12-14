import OMAReductions.R_Erdos1201_erdos_1201_R2
import Mathlib

open Filter Nat

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R2.H1 := by
  intro hcore ε hε η hη
  induction η using EReal.rec with
  | bot => exact absurd hη (not_lt_bot)
  | top =>
    refine ⟨0, ?_⟩
    first
    | (rw [EReal.sub_top]; exact bot_le)
    | simp
  | coe η =>
      have hη' : (0 : ℝ) < η := EReal.coe_pos.mp hη
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη'
      obtain ⟨k, X, hX⟩ := hcore ε hε (j + 1) (by omega)
      refine ⟨k, ?_⟩
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      rw [Filter.eventually_atTop]
      refine ⟨max X 1, fun x hx => ?_⟩
      have h := hX x (le_of_max_le_left hx)
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_of_max_le_right hx
      set c := count (· ∈ Erdos1201.Erdos1201Set ε k) x with hc
      have hR : ((j : ℝ) + 1 - 1) * x ≤ ((j : ℝ) + 1) * c := by
        have : (((j + 1 - 1) * x : ℕ) : ℝ) ≤ (((j + 1) * c : ℕ) : ℝ) := by exact_mod_cast h
        push_cast [Nat.add_sub_cancel] at this
        simpa using this
      have hreal : 1 - η ≤ (c : ℝ) / x := by
        rw [le_div_iff₀ (by linarith)]
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h1 : (1 - η) * x ≤ (1 - 1 / ((j : ℝ) + 1)) * x :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : (1 - 1 / ((j : ℝ) + 1)) * x = ((j : ℝ) + 1 - 1) * x / ((j : ℝ) + 1) := by
          field_simp
        rw [h2] at h1
        have h3 : ((j : ℝ) + 1 - 1) * x / ((j : ℝ) + 1) ≤ c := by
          rw [div_le_iff₀ hj1]
          linarith
        linarith
      have e1 : (1 - η : EReal) = ((1 - η : ℝ) : EReal) := by
        rw [EReal.coe_sub, EReal.coe_one]
      rw [e1]
      try rw [← EReal.coe_div]
      exact EReal.coe_le_coe_iff.mpr hreal
