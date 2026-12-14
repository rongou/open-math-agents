import OMAReductions.R_Erdos813_erdos_813_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos813_erdos_813_R2.H1 := by
  unfold OMA.R_Erdos813_erdos_813_R2.H1
  rintro ⟨a, b, C, D, ha, hb, h1, h2⟩
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine ⟨1 / (a : ℝ), by positivity, 1 / (b : ℝ), by positivity, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ (((3 * a : ℕ) : ℝ))⁻¹)
      (Filter.Eventually.of_forall fun n => ?_)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hh0 : (0 : ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
    have hne : 3 * a ≠ 0 := by omega
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 _), Real.norm_natCast]
    have e1 : (n : ℝ) ^ (1 / 3 + 1 / (a : ℝ) : ℝ) = ((n : ℝ) ^ (a + 3)) ^ (((3 * a : ℕ) : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (n : ℝ) (a + 3), ← Real.rpow_mul hn0]
      congr 1
      push_cast
      field_simp <;> ring
    have hb1 : (n : ℝ) ^ (a + 3) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ (3 * a) := by exact_mod_cast h1 n
    rw [e1]
    calc ((n : ℝ) ^ (a + 3)) ^ (((3 * a : ℕ) : ℝ))⁻¹
        ≤ ((C : ℝ) * (Erdos813.h n : ℝ) ^ (3 * a)) ^ (((3 * a : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hn0 _) hb1 (by positivity)
      _ = (C : ℝ) ^ (((3 * a : ℕ) : ℝ))⁻¹ * (Erdos813.h n : ℝ) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hh0 _), Real.pow_rpow_inv_natCast hh0 hne]
  · refine Asymptotics.IsBigO.of_bound ((D : ℝ) ^ (((2 * b : ℕ) : ℝ))⁻¹)
      (Filter.Eventually.of_forall fun n => ?_)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hh0 : (0 : ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
    have hne : 2 * b ≠ 0 := by omega
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
    have hb1 : (Erdos813.h n : ℝ) ^ (2 * b) ≤ (D : ℝ) * (n : ℝ) ^ (b - 2) := by exact_mod_cast h2 n
    have e2 : ((n : ℝ) ^ (b - 2)) ^ (((2 * b : ℕ) : ℝ))⁻¹ = (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) (b - 2), ← Real.rpow_mul hn0]
      congr 1
      rw [Nat.cast_sub (by omega : 2 ≤ b)]
      push_cast
      field_simp <;> ring
    calc (Erdos813.h n : ℝ) = ((Erdos813.h n : ℝ) ^ (2 * b)) ^ (((2 * b : ℕ) : ℝ))⁻¹ :=
          (Real.pow_rpow_inv_natCast hh0 hne).symm
      _ ≤ ((D : ℝ) * (n : ℝ) ^ (b - 2)) ^ (((2 * b : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hh0 _) hb1 (by positivity)
      _ = (D : ℝ) ^ (((2 * b : ℕ) : ℝ))⁻¹ * ((n : ℝ) ^ (b - 2)) ^ (((2 * b : ℕ) : ℝ))⁻¹ :=
          Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hn0 _)
      _ = (D : ℝ) ^ (((2 * b : ℕ) : ℝ))⁻¹ * (n : ℝ) ^ (1 / 2 - 1 / (b : ℝ) : ℝ) := by rw [e2]
