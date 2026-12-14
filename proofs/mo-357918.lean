import OMAStatements.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hH
  constructor
  · intro h
    let i : (Fin n → ℝ) →+ ((Fin n → ℝ) × (Fin n → ℝ)) :=
      { toFun := fun v => (v, 0)
        map_zero' := rfl
        map_add' := fun _ _ => by simp }
    let K := H.comap i
    have hclosed : IsClosed (K : Set (Fin n → ℝ)) :=
      hH.preimage (continuous_id.prodMk continuous_const)
    have hs (v w : Fin n → ℝ) (hvw : (v, w) ∈ H) : (v - w, w) ∈ H := by
      simpa using h 1 0 1 1 (by norm_num) v w hvw
    have ht (v w : Fin n → ℝ) (hvw : (v, w) ∈ H) : (v, w - v) ∈ H := by
      simpa using h 1 1 0 1 (by norm_num) v w hvw
    have hor (v w : Fin n → ℝ) (hvw : (v, w) ∈ H) : (w, 0) ∈ H := by
      simpa [sub_sub_cancel] using H.sub_mem hvw (hs v w hvw)
    have ver (v w : Fin n → ℝ) (hvw : (v, w) ∈ H) : (0, v) ∈ H := by
      simpa [sub_sub_cancel] using H.sub_mem hvw (ht v w hvw)
    refine ⟨K, hclosed, ?_⟩
    ext ⟨v, w⟩
    change (v, w) ∈ H ↔ (v, 0) ∈ H ∧ (w, 0) ∈ H
    constructor
    · intro hvw
      exact ⟨hor 0 v (ver v w hvw), hor v w hvw⟩
    · rintro ⟨hv, hw⟩
      simpa using H.add_mem hv (ver w 0 hw)
  · rintro ⟨K, _, rfl⟩ a b c d _ v w hvw
    change v ∈ K ∧ w ∈ K at hvw
    exact ⟨K.sub_mem (K.zsmul_mem hvw.1 d) (K.zsmul_mem hvw.2 c),
      K.sub_mem (K.zsmul_mem hvw.2 a) (K.zsmul_mem hvw.1 b)⟩
