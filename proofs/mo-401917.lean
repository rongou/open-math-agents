import OMAStatements.S_mo_401917

open OMA.S_mo_401917

namespace OMA.P_mo_401917

lemma scale_pos {n : ℕ} (φ Φ : Phase n → ℝ) (hφ : ∀ X, 0 < φ X) (hΦ : ∀ X, 0 < Φ X)
    (X : Phase n) (i : Fin n ⊕ Fin n) : 0 < scale φ Φ X i := by
  cases i <;> simp [scale, hφ X, hΦ X]

lemma basis_eq {n : ℕ} (i : Fin n ⊕ Fin n) :
    (fun j => if i = j then (1 : ℝ) else 0) = (Pi.single i 1 : Phase n) := by
  funext j
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg (Ne.symm h)]

end OMA.P_mo_401917

open OMA.P_mo_401917 in
theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  intro n a M φ Φ _ha hM hφ hΦ
  constructor
  · intro h
    choose C hC0 hC using h
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun X T => ?_⟩
    set S := ∑ i, (T i / scale φ Φ X i) ^ 2 with hS
    have hL : fderiv ℝ a X T = ∑ i, T i • fderiv ℝ a X (Pi.single i 1) := by
      have := LinearMap.pi_apply_eq_sum_univ
        ((fderiv ℝ a X : Phase n →L[ℝ] ℂ) : Phase n →ₗ[ℝ] ℂ) T
      simpa [basis_eq] using this
    have hterm : ∀ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ ≤ C i * M X * Real.sqrt S := by
      intro i
      have hs := scale_pos φ Φ hφ hΦ X i
      have h1 : |T i / scale φ Φ X i| ≤ Real.sqrt S := by
        apply Real.abs_le_sqrt
        exact Finset.single_le_sum (f := fun j => (T j / scale φ Φ X j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [norm_smul, Real.norm_eq_abs]
      calc |T i| * ‖fderiv ℝ a X (Pi.single i 1)‖
          ≤ |T i| * (C i * M X / scale φ Φ X i) :=
            mul_le_mul_of_nonneg_left (hC i X) (abs_nonneg _)
        _ = C i * M X * |T i / scale φ Φ X i| := by
            rw [abs_div, abs_of_pos hs]; field_simp
        _ ≤ C i * M X * Real.sqrt S :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (hC0 i) (hM X).le)
    unfold metricNorm
    rw [← hS, hL]
    calc ‖∑ i, T i • fderiv ℝ a X (Pi.single i 1)‖
        ≤ ∑ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * M X * Real.sqrt S := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, C i) * M X * Real.sqrt S := by
          rw [Finset.sum_mul, Finset.sum_mul]
  · rintro ⟨C, hC, h⟩ i
    refine ⟨C, hC, fun X => ?_⟩
    have hs := scale_pos φ Φ hφ hΦ X i
    have hm : metricNorm φ Φ X (Pi.single i 1) = 1 / scale φ Φ X i := by
      unfold metricNorm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [Pi.single_eq_same]
        exact Real.sqrt_sq (by positivity)
      · intro j _ hj
        simp [Pi.single_apply, hj]
    have := h X (Pi.single i 1)
    rw [hm] at this
    calc ‖fderiv ℝ a X (Pi.single i 1)‖ ≤ C * M X * (1 / scale φ Φ X i) := this
      _ = C * M X / scale φ Φ X i := by ring
