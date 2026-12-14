import OMAStatements.S_oeis_a346370
import Mathlib

open OMA.S_oeis_a346370 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a346370.main := by
  intro n hn
  rw [A008733, ← (eq_mul_inv_iff_mul_eq (φ₁ := mk fun k => (a (k + 1) - A093907 (k + 1) : ℚ)) (by simp)).2]
  simp [hn]
  ext k
  ring_nf
  obtain _ | _ | _ | _ | _ | _ | _ | k := k <;> simp [coeff_mul_X_pow', coeff_X, a, A093907] <;> norm_num
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ : ∃ t, k = 4 * t ∨ k = 4 * t + 1 ∨ k = 4 * t + 2 ∨ k = 4 * t + 3 :=
    ⟨k / 4, by omega⟩ <;>
  ring_nf <;>
  push_cast [show ∀ m, (m + t * 4) / 2 = m / 2 + t * 2 by omega,
    show ∀ m, (m + t * 2) ^ 2 / 4 = m ^ 2 / 4 + t * (t + m) by
      intro m; rw [← Nat.add_mul_div_left _ _ four_pos]; ring_nf] <;>
  ring
