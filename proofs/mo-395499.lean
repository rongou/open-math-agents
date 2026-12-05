import OMAStatements.S_mo_395499
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, h⟩
  have h1 := (h 2 1 (Equiv.swap 0 1)).1
  have hempty : IsEmpty { f : ℝ → OMA.S_mo_395499.Mat 2 // ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = (1 : Equiv.Perm (Fin 2)).permMatrix ℝ ∧
      f 1 = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 } := by
    refine ⟨fun ⟨f, hf, h0, h1, horth⟩ => ?_⟩
    have hdet : ContinuousOn (fun t => (f t).det) (Set.Icc 0 1) :=
      (continuous_id.matrix_det).comp_continuousOn hf
    have hd0 : (f 0).det = 1 := by rw [h0, Matrix.det_permutation]; simp
    have hd1 : (f 1).det = -1 := by
      rw [h1, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; simp
    have hz : (0 : ℝ) ∈ Set.Icc ((f 1).det) ((f 0).det) := by
      rw [hd0, hd1]; constructor <;> norm_num
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hdet hz
    have := congrArg Matrix.det (horth t ht)
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    simp only at htz
    rw [htz] at this
    simp at this
  have htop : OMA.S_mo_395499.intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold OMA.S_mo_395499.intrinsic
    exact iInf_of_empty _
  rw [htop] at h1
  exact absurd h1 (by simp)
