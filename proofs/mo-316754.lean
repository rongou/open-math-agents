import OMAStatements.S_mo_316754
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open OMA.S_mo_316754

private def cross3 (x v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => x 1 * v 2 - x 2 * v 1
  | 1 => x 2 * v 0 - x 0 * v 2
  | 2 => x 0 * v 1 - x 1 * v 0

private def frameMat (x v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![x, v, cross3 x v]

private lemma frameMat_mem_SO3 {x v : Fin 3 → ℝ}
    (hx : dotProduct x x = 1) (hv : dotProduct v v = 1) (hxv : dotProduct x v = 0) :
    frameMat x v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simp only [dotProduct, Fin.sum_univ_three] at hx hv hxv
  have hlag :
      (x 1 * v 2 - x 2 * v 1) ^ 2 + (x 2 * v 0 - x 0 * v 2) ^ 2 + (x 0 * v 1 - x 1 * v 0) ^ 2 = 1 := by
    nlinarith
  have hmul : frameMat x v * (frameMat x v).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameMat, cross3, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;>
      nlinarith
  have hdet : (frameMat x v).det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [frameMat, cross3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith
  have hunit : IsUnit (frameMat x v).det := by rw [hdet]; exact isUnit_one
  have hinv : (frameMat x v)⁻¹ = (frameMat x v).transpose := by
    calc
      (frameMat x v)⁻¹ = (frameMat x v)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (frameMat x v)⁻¹ * (frameMat x v * (frameMat x v).transpose) := by rw [hmul]
      _ = ((frameMat x v)⁻¹ * frameMat x v) * (frameMat x v).transpose :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (frameMat x v).transpose := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (frameMat x v).transpose := Matrix.one_mul _
  have hmul' : (frameMat x v).transpose * frameMat x v = 1 := by
    rw [← hinv]
    exact Matrix.nonsing_inv_mul _ hunit
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨⟨hmul', hmul⟩, hdet⟩

theorem OMA.solution : type_of% @OMA.S_mo_316754.main := by
  let toFun : POC → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun p => ⟨frameMat p.1.1 p.1.2, frameMat_mem_SO3 p.2.1 p.2.2.1 p.2.2.2⟩
  let invFun : Matrix.specialOrthogonalGroup (Fin 3) ℝ → POC :=
    fun M => ⟨(M.1 0, M.1 1), by
      have hSO := Matrix.mem_specialOrthogonalGroup_iff.mp M.2
      have horth : M.1 * M.1.transpose = 1 := hSO.1.2
      have h00 := congrFun (congrFun horth 0) 0
      have h11 := congrFun (congrFun horth 1) 1
      have h01 := congrFun (congrFun horth 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.reduceEq] at h00 h11 h01
      exact ⟨h00, h11, h01⟩⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun p => by
      apply Subtype.ext
      ext k <;> fin_cases k <;> rfl
    right_inv := fun M => by
      apply Subtype.ext
      have hSO := Matrix.mem_specialOrthogonalGroup_iff.mp M.2
      have horth : M.1 * M.1.transpose = 1 := hSO.1.2
      have h00 := congrFun (congrFun horth 0) 0
      have h11 := congrFun (congrFun horth 1) 1
      have h22 := congrFun (congrFun horth 2) 2
      have h01 := congrFun (congrFun horth 0) 1
      have hdet := hSO.2
      rw [Matrix.det_fin_three] at hdet
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.reduceEq, Fin.sum_univ_three] at h00 h11 h22 h01
      set w0 := M.1 0 1 * M.1 1 2 - M.1 0 2 * M.1 1 1
      set w1 := M.1 0 2 * M.1 1 0 - M.1 0 0 * M.1 1 2
      set w2 := M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0
      have hsq : (M.1 2 0 - w0) ^ 2 + (M.1 2 1 - w1) ^ 2 + (M.1 2 2 - w2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (M.1 2 0 - w0), sq_nonneg (M.1 2 1 - w1), sq_nonneg (M.1 2 2 - w2)]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toFun, invFun, frameMat, cross3] <;>
        nlinarith [sq_nonneg (M.1 2 0 - w0), sq_nonneg (M.1 2 1 - w1), sq_nonneg (M.1 2 2 - w2)]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have h1 : ∀ k : Fin 3, Continuous (fun p : POC => p.1.1 k) := fun k =>
        (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)
      have h2 : ∀ k : Fin 3, Continuous (fun p : POC => p.1.2 k) := fun k =>
        (continuous_apply k).comp (continuous_snd.comp continuous_subtype_val)
      fin_cases i <;> fin_cases j <;>
        simp only [frameMat, cross3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      · exact h1 0
      · exact h1 1
      · exact h1 2
      · exact h2 0
      · exact h2 1
      · exact h2 2
      · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
      · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
      · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ ?_
      · refine continuous_pi fun j => ?_
        exact (continuous_apply j).comp ((continuous_apply 0).comp continuous_subtype_val)
      · refine continuous_pi fun j => ?_
        exact (continuous_apply j).comp ((continuous_apply 1).comp continuous_subtype_val)
  }⟩
