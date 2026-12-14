import OMAStatements.S_arxiv_2205_09213
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := fun h => by
  have himg : (fun μ : ℝ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) = {1} := by
    rw [spectrum.one_eq, Set.image_singleton]
    simp
  have h1 := h 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 Matrix.isSymm_one
    (by rw [himg]; exact isGreatest_singleton) one_pos
    (by
      constructor
      · exact Set.mem_insert _ _
      · rintro x (rfl | ⟨i, j, hij, -⟩)
        · exact le_rfl
        · exact absurd (Subsingleton.elim i j) hij)
  have h2 := h1.2.1
  have e : OMA.S_arxiv_2205_09213.Bplus 1 1 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    unfold OMA.S_arxiv_2205_09213.Bplus
    simp
  rw [e] at h2
  have h3 := h2.det_pos
  simp at h3
