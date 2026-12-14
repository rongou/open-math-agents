import OMAStatements.S_arxiv_2110_02024

open OMA.S_arxiv_2110_02024

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_02024.main := by
  let A : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 1, -1, 1, 0, 0;
      0, 0, 1, -1, 1, 0; 0, 0, 0, 1, 0, 0]
  have h8 : A ^ 8 = 1 := by decide
  have ho : orderOf A = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by decide : ¬ A ^ 2 ^ 2 = 1) h8
  have hA : IsASM A := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i => by fin_cases i <;> decide, fun j => by fin_cases j <;> decide,
    fun i k => by fin_cases i <;> fin_cases k <;> decide, fun j k => by fin_cases j <;> fin_cases k <;> decide⟩
  refine ⟨6, A, hA, isOfFinOrder_iff_pow_eq_one.2 ⟨_, by decide, h8⟩, fun σ h => ?_⟩
  have h1 : orderOf (σ.permMatrix ℤ) ∣ orderOf σ := by
    rw [show σ.permMatrix ℤ = Matrix.permMatrixHom (n := Fin 6) (R := ℤ) σ⁻¹ by
      simp [Matrix.permMatrixHom_apply]]
    exact orderOf_inv σ ▸ orderOf_map_dvd _ _
  have h2 : orderOf σ ∣ 60 := by
    rw [← σ.lcm_cycleType]; refine Multiset.lcm_dvd.2 fun b hb => ?_
    have := σ.two_le_of_mem_cycleType hb
    have : b ≤ 6 := (Multiset.le_sum_of_mem hb).trans (by simpa using σ.sum_cycleType_le)
    interval_cases b <;> decide
  have hd := (ho ▸ h ▸ h1).trans h2
  omega
