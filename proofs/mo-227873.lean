import OMAStatements.S_mo_227873
import Mathlib

open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  classical
  intro 𝕜 _ m n A B ε δ hε hδ hAB
  have key : ∀ (A B : Matrix (Fin m) (Fin n) 𝕜), dist A B ≤ δ →
      OMA.S_mo_227873.toleranceRank A (ε + δ) (add_nonneg hε hδ) ≤
        OMA.S_mo_227873.toleranceRank B ε hε := by
    intro A B hAB
    unfold OMA.S_mo_227873.toleranceRank
    obtain ⟨C, hC, hCr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜,
        dist B C ≤ ε ∧ C.rank = k from ⟨B.rank, B, by simpa using hε, rfl⟩)
    apply Nat.find_min'
    refine ⟨C, ?_, hCr⟩
    calc dist A C ≤ dist A B + dist B C := dist_triangle _ _ _
      _ ≤ ε + δ := by linarith
  refine ⟨?_, key A B hAB, key B A (by rwa [dist_comm])⟩
  unfold OMA.S_mo_227873.toleranceRank
  apply le_antisymm
  · exact Nat.find_min' _ ⟨A, by simp, rfl⟩
  · obtain ⟨C, hC, hCr⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ C : Matrix (Fin m) (Fin n) 𝕜,
        dist A C ≤ 0 ∧ C.rank = k from ⟨A.rank, A, by simp, rfl⟩)
    have : A = C := dist_le_zero.mp hC
    subst this
    exact hCr.le
