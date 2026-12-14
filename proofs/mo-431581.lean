import OMAStatements.S_mo_431581
import Mathlib

open OMA.S_mo_431581 Matrix Finset

theorem s (k : Fin 3) (θ : ℝ) :
    axisRotate (Pi.single k 1) θ (Pi.single k 1) = Pi.single k 1 := by
  funext i
  simp only [axisRotate, cross_self, Pi.zero_apply, mul_zero, add_zero]
  rw [dotProduct_single, Pi.single_eq_same]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431581.main) := by
  intro h
  obtain ⟨R, θ, -, -, h3, -, h5⟩ := h (fun k => Pi.single k 1) (fun k => Pi.single k 1)
    (fun k => by rw [dotProduct_single, Pi.single_eq_same, mul_one])
  apply h3
  simp only [objective, s] at h5
  have hz : ∀ k i, ((Pi.single k (1:ℝ) : Fin 3 → ℝ) i - R.mulVec (Pi.single k 1) i) ^ 2 = 0 := by
    intro k i
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).1 h5 k (mem_univ _)) i
      (mem_univ _)
  ext i k
  have := hz k i
  rw [sq_eq_zero_iff, sub_eq_zero, mulVec_single_one] at this
  rw [one_apply]
  simp only [Matrix.col_apply] at this
  rw [← this]
  by_cases hik : i = k <;> simp [Pi.single_apply, hik]
