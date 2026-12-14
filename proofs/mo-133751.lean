import OMAStatements.S_mo_133751
import Mathlib

open OMA.S_mo_133751 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_133751.main := by
  intro m n hnm A B _
  set K : Set (Matrix (Fin m) (Fin n) ℝ) := {X | X.transpose * X = 1}
  have hbd : K ⊆ Set.univ.pi (fun _ : Fin m => Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) := by
    intro X hX i _ j _
    have h := congrFun (congrFun hX j) j
    simp only [mul_apply, transpose_apply, one_apply_eq] at h
    have hle : X i j * X i j ≤ ∑ k : Fin m, X k j * X k j :=
      single_le_sum (f := fun k => X k j * X k j) (fun k _ => mul_self_nonneg _)
        (mem_univ i)
    constructor <;> nlinarith
  have hcl : IsClosed K := by
    apply isClosed_eq _ continuous_const
    exact continuous_id.matrix_transpose.matrix_mul continuous_id
  have hcomp : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).of_isClosed_subset hcl hbd
  have hne : K.Nonempty := by
    refine ⟨Matrix.of (fun i j => if i = Fin.castLE hnm.le j then 1 else 0), ?_⟩
    ext j j'
    simp only [mul_apply, transpose_apply, of_apply,
      one_apply, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    simp only [mem_univ, if_true]
    by_cases h : j = j'
    · simp [h]
    · rw [if_neg, if_neg h]
      intro h'
      exact h (Fin.castLE_injective _ h')
  have hf : Continuous (fun X : Matrix (Fin m) (Fin n) ℝ =>
      (X.transpose * A * X).trace + (X.transpose * B).trace) := by
    fun_prop
  obtain ⟨X, hX, hmin⟩ := hcomp.exists_isMinOn hne hf.continuousOn
  exact ⟨X, hX, fun Y hY => hmin hY⟩
