import OMAStatements.S_mo_86662
import Mathlib

open OMA.S_mo_86662

theorem OMA.solution : type_of% @OMA.S_mo_86662.main := by
  intro n p
  constructor
  · rintro ⟨A, s, rfl⟩
    refine ⟨A, s, rfl, ?_⟩
    let B := A.map (Int.castRingHom ℝ)
    have g : B.IsHermitian := by ext i j; simp [B, s.apply]
    rw [← Matrix.charpoly_map]
    let C : ℝ := B.charpoly.cauchyBound
    have v (k : Fin n) : ‖g.eigenvalues k‖ ≤ C := by
      exact_mod_cast ((Matrix.mem_spectrum_iff_isRoot_charpoly.1 (g.eigenvalues_mem_spectrum_real k)).norm_lt_cauchyBound B.charpoly_monic.ne_zero).le
    let U : Matrix (Fin n) (Fin n) ℝ := g.eigenvectorUnitary
    have w (i j : Fin n) : ‖U i j‖ ≤ 1 := entry_norm_bound_of_unitary g.eigenvectorUnitary.property i j
    intro i j
    change ‖B i j‖ ≤ n * C
    have e : B i j = ∑ k, (U i k * g.eigenvalues k) * U j k := by
      conv_lhs => rw [g.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal, U, Matrix.star_apply]
    rw [e]
    calc
      _ ≤ ∑ k : Fin n, ‖U i k * g.eigenvalues k * U j k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, C := by
        apply Finset.sum_le_sum
        intro k _
        simp only [norm_mul]
        calc
          _ ≤ (1 * C) * 1 := by gcongr <;> first | exact w _ _ | exact v _
          _ = C := by ring
      _ = _ := by simp
  · rintro ⟨A, hA, hp, _⟩
    exact ⟨A, hA, hp⟩
