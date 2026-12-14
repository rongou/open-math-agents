import OMAStatements.S_mo_177045
import Mathlib

/-!
The square matrix `N = M.submatrix R C` is invertible, so its columns are independent and so are
the `k` columns selected by `I`. The `l × k` matrix `P` they form has rank `k`, hence `k` of its
rows are linearly independent; the square matrix made of those rows is invertible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m n k l _ M R C I hdet
  let P : Matrix (Fin l) (Fin k) ℂ := (M.submatrix R C).submatrix id I
  have hcols : LinearIndependent ℂ P.col := by
    have h1 : LinearIndependent ℂ (M.submatrix R C).col :=
      Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact h1.comp I I.injective
  have hr : Module.finrank ℂ (Submodule.span ℂ (Set.range P.row)) = k := by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose,
      LinearIndependent.rank_matrix (M := P.transpose) (by rw [Matrix.row_transpose]; exact hcols),
      Fintype.card_fin]
  obtain ⟨f, hfs, -, hf⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range P.row)
  have hf' : LinearIndependent ℂ (f ∘ Fin.cast hr.symm) := hf.comp _ (Fin.cast_injective _)
  choose g hg using fun i : Fin k => Set.mem_range.mp (hfs (Fin.cast hr.symm i))
  have ginj : Function.Injective g := by
    intro i j hij
    apply hf'.injective
    show f (Fin.cast hr.symm i) = f (Fin.cast hr.symm j)
    rw [← hg i, ← hg j, hij]
  refine ⟨⟨g, ginj⟩, ?_⟩
  have hrow : (M.submatrix (R ∘ (⟨g, ginj⟩ : Fin k ↪ Fin l)) (C ∘ I)).row
      = f ∘ Fin.cast hr.symm := by
    funext i
    rw [Function.comp_apply, ← hg i]
    rfl
  have hU : IsUnit (M.submatrix (R ∘ (⟨g, ginj⟩ : Fin k ↪ Fin l)) (C ∘ I)) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (by rw [hrow]; exact hf')
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
