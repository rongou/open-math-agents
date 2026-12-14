import OMAStatements.S_mo_336774

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hc hb
  have hn : U ∈ nhds (0:E) := hU.mem_nhds h0
  have ha : Absorbent ℝ U := absorbent_nhds_zero hn
  have hv : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).2 hb
  exact ⟨continuous_gauge hc hn, fun x => ⟨gauge_nonneg x, gauge_eq_zero ha hv⟩,
    fun r x hr => by rw [gauge_smul_of_nonneg hr, smul_eq_mul],
    fun x y => gauge_add_le hc ha x y, setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 hU⟩
