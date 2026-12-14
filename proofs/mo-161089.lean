import OMAStatements.S_mo_161089
open OMA.S_mo_161089 Matrix

lemma bal (a : ℝ) (p : Fin 3 → ℝ) : Balance a p ↔
    p 0 * (p 1+p 2) = 0 ∧ p 1 * (p 0+p 2) = p 0*a ∧ p 2 * (p 0+p 1) = 0 := by
  simp [Balance,Fin.forall_fin_succ, vecMul, dotProduct, Fin.sum_univ_three, A, B]

theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a ha p hp
  rw [bal]
  constructor
  · rintro ⟨h0,h1,h2⟩
    have hx : p 0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · have hy : p 1 = 0 := by linarith [hp 1, hp 2]
        rw [hy, zero_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right ha.ne'
    rw [hx, zero_add, zero_mul] at h1
    exact ⟨hx, mul_eq_zero.mp h1⟩
  · rintro ⟨hx, hy | hz⟩ <;> simp_all
