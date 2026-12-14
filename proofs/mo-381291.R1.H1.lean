import OMAReductions.R_mo_381291_R1

namespace OMA.R_mo_381291_R1_H1

open OMA.S_mo_381291

theorem row_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    (h : (A * A.transpose) i i = 0) : A i = 0 := by
  rw [Matrix.mul_apply] at h
  exact dotProduct_self_eq_zero.mp h

theorem eq_zero_of_mem_Q {m n : ℕ} (hnm : n < m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ Q m n) :
    A = 0 := by
  obtain ⟨c, hc⟩ := hA
  have hc0 : c = 0 := by
    by_contra hne
    have hr : (A * A.transpose).rank = m := by
      rw [hc, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
        Matrix.rank_one, Fintype.card_fin]
    have hle : (A * A.transpose).rank ≤ n :=
      (Matrix.rank_mul_le_left A A.transpose).trans (Matrix.rank_le_width A)
    omega
  rw [hc0, zero_smul] at hc
  ext i j
  have hi := row_eq_zero (i := i) (by rw [hc]; rfl)
  simpa using congrFun hi j

theorem rho_eq_zero : ∀ m n : ℕ, n < m → rho m n = 0 := by
  intro m n hnm
  have hS : {d : ℕ | ∃ W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ),
      (W : Set (Matrix (Fin m) (Fin n) ℝ)) ⊆ Q m n ∧ Module.finrank ℝ W = d} = {0} := by
    ext d
    constructor
    · rintro ⟨W, hW, rfl⟩
      have hbot : W = ⊥ := by
        rw [eq_bot_iff]
        intro A hA
        exact (Submodule.mem_bot ℝ).mpr (eq_zero_of_mem_Q hnm (hW hA))
      subst hbot
      simp
    · rintro rfl
      refine ⟨⊥, ?_, by simp⟩
      intro A hA
      rw [SetLike.mem_coe, Submodule.mem_bot] at hA
      exact ⟨0, by simp [hA]⟩
  unfold rho
  rw [hS, csSup_singleton]

end OMA.R_mo_381291_R1_H1

theorem OMA.solution : OMA.R_mo_381291_R1.H1 :=
  OMA.R_mo_381291_R1_H1.rho_eq_zero
