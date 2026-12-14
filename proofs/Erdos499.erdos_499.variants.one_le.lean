import FormalConjectures.ErdosProblems.«499»

open Finset

theorem OMA.solution : type_of% @Erdos499.erdos_499.variants.one_le := by
  intro n hn M hM
  obtain ⟨w, hw, h1, hd⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have e (i j : Fin n) : M i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
    rw [← hd]
    simp [Matrix.sum_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, mul_ite]
  have key : ∑ σ, w σ * ∑ i, M i (σ i) = ∑ i, ∑ j, M i j ^ 2 := by
    simp_rw [sq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => enter [2, j, 2]; rw [e]
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp [mul_comm]
  have ht : ∑ σ ∈ univ.filter (fun σ => w σ ≠ 0), w σ = 1 := by
    rwa [sum_filter_ne_zero]
  obtain ⟨σ, hσ, hd1⟩ := exists_le_of_sum_le (nonempty_of_sum_ne_zero (ht.trans_ne one_ne_zero))
    (g := fun σ => w σ * ∑ i, M i (σ i)) (by
      rw [ht, sum_filter_of_ne (fun σ _ => left_ne_zero_of_mul), key]
      have := sum_le_sum fun i (_ : i ∈ univ) =>
        sum_row_of_mem_doublyStochastic hM i ▸ sq_sum_le_card_mul_sum_sq (s := univ) (f := M i)
      simp [← mul_sum] at this
      nlinarith [(by exact_mod_cast hn : (0 : ℝ) < n)])
  have hσ : 0 < w σ := (hw σ).lt_of_ne (mem_filter.mp hσ).2.symm
  refine ⟨σ, fun i => ?_, le_of_mul_le_mul_left (by simpa using hd1) hσ⟩
  rw [e]
  exact (sum_pos' (fun τ _ => by split <;> simp [hw])
    ⟨σ, mem_univ _, by simpa using hσ⟩).ne'
