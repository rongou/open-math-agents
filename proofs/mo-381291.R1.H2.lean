import OMAReductions.R_mo_381291_R1

namespace OMA.R_mo_381291_R1_H2

open OMA.S_mo_381291

theorem mem_Q_one {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) : A ∈ Q 1 n := by
  refine ⟨(A * A.transpose) 0 0, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem rho_one : ∀ n : ℕ, rho 1 n = n := by
  intro n
  have hfin : Module.finrank ℝ (Matrix (Fin 1) (Fin n) ℝ) = n := by
    rw [Module.finrank_matrix]
    simp
  apply IsGreatest.csSup_eq
  refine ⟨⟨⊤, fun A _ => mem_Q_one A, by rw [finrank_top, hfin]⟩, ?_⟩
  rintro d ⟨W, -, rfl⟩
  exact (Submodule.finrank_le W).trans hfin.le

end OMA.R_mo_381291_R1_H2

theorem OMA.solution : OMA.R_mo_381291_R1.H2 :=
  OMA.R_mo_381291_R1_H2.rho_one
