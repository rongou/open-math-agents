import OMAStatements.S_mo_229620

open Filter Finset Topology

theorem OMA.solution : type_of% @OMA.S_mo_229620.main := by
  intro q hq
  set c : ℕ → ℂ := fun n => (∏ k ∈ Icc 1 n, (1 - q ^ k))⁻¹ with hcdef
  have hne : ∀ k : ℕ, 1 ≤ k → (1 - q ^ k) ≠ 0 := by
    intro k hk h0
    have h2 : ‖q‖ ^ k = 1 := by rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
    have h3 : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hprod : ∀ n, (∏ k ∈ Icc 1 n, (1 - q ^ k)) ≠ 0 := by
    intro n
    rw [prod_ne_zero_iff]
    intro k hk
    exact hne k (mem_Icc.mp hk).1
  have hratio : ∀ n : ℕ, ‖c n.succ‖ / ‖c n‖ = ‖1 - q ^ (n + 1)‖⁻¹ := by
    intro n
    simp only [hcdef]
    rw [Nat.succ_eq_add_one, prod_Icc_succ_top (by omega), mul_inv, norm_mul, norm_inv,
      norm_inv]
    have h1 : ‖∏ k ∈ Icc 1 n, (1 - q ^ k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hprod n)
    field_simp
  have hlim : Tendsto (fun n : ℕ => ‖c n.succ‖ / ‖c n‖) atTop (𝓝 ((1 : NNReal) : ℝ)) := by
    simp_rw [hratio]
    have h1 : Tendsto (fun n : ℕ => ‖1 - q ^ (n + 1)‖) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1))
      simpa using this.norm
    have := h1.inv₀ one_ne_zero
    simpa using this
  rw [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ c one_ne_zero hlim]
  simp
