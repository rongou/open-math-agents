import OMAStatements.S_mo_363141
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  intro h
  set q : Fin 4 → Fin 1 → ℝ := fun i _ => ![1, -1, 1, -1] i with hq
  set p : Fin 4 → Fin 1 → ℝ := fun i _ => 2 * ![1, -1, 1, -1] i with hp
  set Sp : Matrix (Fin 1) (Fin 1) ℝ := (1/4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) with hSp
  set Sq : Matrix (Fin 1) (Fin 1) ℝ := (1/2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) with hSq
  have span1 : ∀ r : Fin 4 → Fin 1 → ℝ, r 0 = (fun _ => r 0 0) → r 0 0 ≠ 0 →
      Submodule.span ℝ (Set.range r) = ⊤ := by
    intro r hr h0
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = (v 0 / r 0 0) • r 0 := by
      ext j
      fin_cases j
      simp [h0]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  obtain ⟨X, hX, -, hpX⟩ := h 1 4 p q Sp Sq
    (by ext j; simp [p, Fin.sum_univ_four])
    (by ext j; simp [q, Fin.sum_univ_four])
    (span1 p (by ext j; fin_cases j; rfl) (by simp [p]))
    (span1 q (by ext j; fin_cases j; rfl) (by simp [q]))
    (Matrix.PosDef.one.smul (by norm_num))
    (Matrix.PosDef.one.smul (by norm_num))
    (by ext i j; fin_cases i; fin_cases j; simp [p, Sp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply]; norm_num)
    (by ext i j; fin_cases i; fin_cases j; simp [q, Sq, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply]; norm_num)
    (Or.inl (by
      rw [Matrix.det_fin_one]
      simp [p, q, Sp, Sq, Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      norm_num))
  have h1 := congrFun (congrFun hX 0) 0
  have h2 := congrFun (hpX 0) 0
  simp [p, q, Matrix.mul_apply, Matrix.mulVec, dotProduct] at h1 h2
  nlinarith
