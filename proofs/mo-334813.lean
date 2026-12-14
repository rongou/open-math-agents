-- Upstream: statements/mo-334813.lean (declaration OMA.S_mo_334813.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_334813
import Mathlib

open OMA.S_mo_334813

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun lam hlam p q hd => ?_, fun C u d' hC hu hcu hdd p q hd => ?_⟩
  · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _), Real.mul_rpow hlam.le hd.le]
    calc lam ^ ((2:ℝ) - n) * |G p q| ≤ lam ^ ((2:ℝ) - n) * (A * d p q ^ ((2:ℝ) - n)) :=
          mul_le_mul_of_nonneg_left (hG p q hd) (Real.rpow_pos_of_pos hlam _).le
      _ = _ := by ring
  · have hne : (n:ℝ) - 2 ≠ 0 := (by linarith : (0:ℝ) < n - 2).ne'
    have hk0 : 0 < ((n:ℝ) - 2) / 2 := by linarith
    have hinv : ∀ x, (u x)⁻¹ ≤ C ^ (((n:ℝ) - 2) / 2) := by
      intro x
      have h1 := Real.rpow_le_rpow (inv_nonneg.2 hC.le) (hcu x) hk0.le
      rw [← Real.rpow_mul (hu x).le, show 2 / ((n:ℝ) - 2) * (((n:ℝ) - 2) / 2) = 1 by field_simp,
        Real.rpow_one, Real.inv_rpow hC.le] at h1
      exact (inv_le_comm₀ (hu x) (Real.rpow_pos_of_pos hC _)).2 h1
    have hd' : 0 < d' p q := lt_of_lt_of_le (mul_pos (inv_pos.2 hC) hd) (hdd p q hd).1
    have hdpow : d p q ^ ((2:ℝ) - n) ≤ C ^ ((n:ℝ) - 2) * d' p q ^ ((2:ℝ) - n) := by
      have h2 := Real.rpow_le_rpow_of_nonpos hd' (hdd p q hd).2 (by linarith : (2:ℝ) - n ≤ 0)
      rw [Real.mul_rpow hC.le hd.le] at h2
      calc d p q ^ ((2:ℝ) - n) = C ^ ((n:ℝ) - 2) * (C ^ ((2:ℝ) - n) * d p q ^ ((2:ℝ) - n)) := by
            rw [← mul_assoc, ← Real.rpow_add hC, show ((n:ℝ) - 2) + (2 - n) = 0 by ring,
              Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hC _).le
    have hu2 : (u p)⁻¹ * (u q)⁻¹ ≤ C ^ ((n:ℝ) - 2) := by
      calc (u p)⁻¹ * (u q)⁻¹ ≤ C ^ (((n:ℝ) - 2) / 2) * C ^ (((n:ℝ) - 2) / 2) :=
            mul_le_mul (hinv p) (hinv q) (inv_nonneg.2 (hu q).le) (Real.rpow_pos_of_pos hC _).le
        _ = _ := by rw [← Real.rpow_add hC]; congr 1; ring
    rw [abs_mul, abs_of_pos (mul_pos (inv_pos.2 (hu p)) (inv_pos.2 (hu q)))]
    calc (u p)⁻¹ * (u q)⁻¹ * |G p q| ≤ C ^ ((n:ℝ) - 2) * (A * d p q ^ ((2:ℝ) - n)) :=
          mul_le_mul hu2 (hG p q hd) (abs_nonneg _) (Real.rpow_pos_of_pos hC _).le
      _ ≤ C ^ ((n:ℝ) - 2) * (A * (C ^ ((n:ℝ) - 2) * d' p q ^ ((2:ℝ) - n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdpow hA) (Real.rpow_pos_of_pos hC _).le
      _ = C ^ (2 * ((n:ℝ) - 2)) * A * d' p q ^ ((2:ℝ) - n) := by
          rw [show 2 * ((n:ℝ) - 2) = ((n:ℝ) - 2) + ((n:ℝ) - 2) by ring, Real.rpow_add hC]; ring
