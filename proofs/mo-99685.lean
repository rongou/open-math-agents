import OMAStatements.S_mo_99685

-- Forward: an idempotent takes values 0 and 1 only, and if it took both, the intermediate value
-- theorem would give the value 1/2. Backward: a continuous Bool-valued map gives an idempotent.
theorem OMA.solution : type_of% @OMA.S_mo_99685.main := fun X _ => ⟨fun _ e he => by
  have k x : e x = 0 ∨ e x = 1 := IsIdempotentElem.iff_eq_zero_or_one.1 (DFunLike.congr_fun he x)
  by_contra! h
  simp only [DFunLike.ne_iff] at h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨z, hz⟩ := intermediate_value_univ b a e.continuous (show (1/2:ℝ) ∈ Set.Icc (e b) (e a) by
    norm_num [(k a).resolve_left ha, (k b).resolve_right hb])
  rcases k z with h | h <;> linarith, fun h => preconnectedSpace_of_forall_constant fun f hf x y => by
  rcases h ⟨fun x => (f x).toNat, by fun_prop⟩ (by ext z; simp; cases f z <;> simp) with h | h <;>
  simp_all [ContinuousMap.ext_iff]⟩
