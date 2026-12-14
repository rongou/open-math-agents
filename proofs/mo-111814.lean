import OMAStatements.S_mo_111814

-- Disproof for MathOverflow 111814: with 1x1 blocks A = B = 1, C = D = 0 (all diagonal, A has the
-- single eigenvalue 1), M = 1 + N with N^2 = 0, so M^k = 1 + k N and the (1,0) entry k diverges.

namespace OMA.P111814

open Matrix Filter Topology OMA.S_mo_111814

/-- The nilpotent part: a single `1` in block `(1, 0)`. -/
def N : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
  fun p q => if p.1 = 1 ∧ q.1 = 0 then 1 else 0

theorem M_eq : blockM (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 = 1 + N := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases i; fin_cases j
  fin_cases a <;> fin_cases b <;> simp [blockM, N, Matrix.one_apply]

theorem N_sq : N * N = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one, N,
    Matrix.of_apply, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp

theorem pow_eq (k : ℕ) : (1 + N) ^ k = 1 + (k : ℝ) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, N_sq, smul_zero, Nat.cast_succ]
    rw [add_smul, one_smul]
    abel

theorem entry (k : ℕ) :
    (blockM (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 ^ k) (1, 0) (0, 0) = k := by
  rw [M_eq, pow_eq]
  simp [N]

theorem diag_one : IsDiagonalizable (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨1, isUnit_one, fun _ => 1, by simp⟩

theorem diag_zero : IsDiagonalizable (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨1, isUnit_one, fun _ => 0, by simp⟩

end OMA.P111814

open OMA.P111814 Filter Topology OMA.S_mo_111814 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111814.main) := by
  intro h
  obtain ⟨L, hL⟩ := h 1 1 1 0 0 ⟨1, isUnit_one, fun _ => 1, by simp, ⟨0, rfl⟩, fun _ => Or.inl rfl⟩
    diag_one diag_zero diag_zero
  have h1 :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL (1, 0)) (0, 0)
  simp only [entry] at h1
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ h1

