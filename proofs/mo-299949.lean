import OMAStatements.S_mo_299949

open Matrix

lemma OMA.diag_aux {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i
      = ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hd⟩
    have hBW : B * (Bᴴ * W) = W := by
      rw [← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, hW1, Matrix.mul_one]
    refine ⟨Bᴴ * W, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hBW, hW1]
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W, hW2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul, hB]
    · intro i
      have := hd i
      rw [OMA.diag_aux, ← hBW] at this
      exact_mod_cast this.symm
  · rintro ⟨U, hU1, hU2, hd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hU1]
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul]
    · intro i
      rw [OMA.diag_aux, hd i]
