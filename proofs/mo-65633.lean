import OMAStatements.S_mo_65633
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E hE1 hpos
  constructor
  · intro X Y
    have hquad : ∀ t : ℝ, 0 ≤ E (X * X) + 2 * t * E (X * Y) + t ^ 2 * E (Y * Y) := by
      intro t
      have h0 := hpos (X + t • Y)
      have hexp : (X + t • Y) * (X + t • Y) =
          X * X + (2 * t) • (X * Y) + (t ^ 2) • (Y * Y) := by
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
          mul_comm Y X]
        rw [show (2 * t) • (X * Y) = t • (X * Y) + t • (X * Y) by rw [two_mul, add_smul]]
        rw [sq]
        abel
      rw [hexp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
      linarith
    have hYY : 0 ≤ E (Y * Y) := hpos Y
    rcases eq_or_lt_of_le hYY with h0 | hgt
    · have hXY : E (X * Y) = 0 := by
        by_contra hne
        have h1 := hquad (-(E (X * X) + 1) / (2 * E (X * Y)))
        rw [← h0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(E (X * X) + 1) / (2 * E (X * Y))) * E (X * Y) = -(E (X * X) + 1) := by
          field_simp [hne]
        linarith
      rw [hXY, ← h0]
      norm_num
    · have h1 := hquad (-E (X * Y) / E (Y * Y))
      have hne : E (Y * Y) ≠ 0 := ne_of_gt hgt
      have h2 : E (X * X) + 2 * (-E (X * Y) / E (Y * Y)) * E (X * Y) +
          (-E (X * Y) / E (Y * Y)) ^ 2 * E (Y * Y) =
          (E (X * X) * E (Y * Y) - (E (X * Y)) ^ 2) / E (Y * Y) := by
        field_simp [hne]
        ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
  · intro X
    have hexp : (X - E X • (1 : A)) * (X - E X • (1 : A)) =
        X * X - (2 * E X) • X + ((E X) ^ 2) • (1 : A) := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
        one_mul, mul_one, mul_one]
      rw [show (2 * E X) • X = E X • X + E X • X by rw [two_mul, add_smul]]
      rw [sq]
      abel
    have hvar : E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 := by
      rw [hexp, map_add, map_sub, map_smul, map_smul, hE1, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨hvar, ?_⟩
    rw [← hvar]
    exact hpos (X - E X • (1 : A))
