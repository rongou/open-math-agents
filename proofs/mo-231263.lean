import OMAStatements.S_mo_231263
import Mathlib
open OMA.S_mo_231263

private lemma comm_identity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A.transpose = -A) (v : Fin d → ℝ) :
    block A 0 * off v - off v * block A 0 = off (A.mulVec v) := by
  have hh : -Matrix.replicateRow Unit (A.mulVec v) =
      Matrix.replicateRow Unit v * A := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hk : A k j = - A j k := congrFun (congrFun h j) k
    rw [hk]
    ring
  simp [block, off, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec, hh]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks]

private lemma conj_identity {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v) := by
  simp [block, off, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_231263.main := fun d => by
  refine ⟨fun v w h => funext fun i => congrFun (congrFun h (.inl i)) (.inr ()), fun v w c => ?_, fun X => ⟨?_, fun ⟨hs, hz, hl⟩ => ⟨fun i => X (.inl i) (.inr ()), ?_⟩⟩, fun A h v => comm_identity A h v, fun Q _ v => conj_identity Q v⟩
  · ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks] <;> ring
  · rintro ⟨v, rfl⟩
    refine ⟨?_, by simp [off], by simp [off]⟩
    ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks]
  · have := fun j => congrFun (congrFun hs (.inl j)) (.inr ())
    simp at this
    ext (i|i) (j|j) <;> simp [off, Matrix.fromBlocks, hz, hl, this]
