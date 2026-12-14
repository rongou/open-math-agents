import OMAStatements.S_mo_430912

open OMA.S_mo_430912

theorem OMA.solution : type_of% @OMA.S_mo_430912.main := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_⟩
  rintro ⟨D, E, V, h0, _, hsucc, hom, hcard⟩
  have h1 : E (V 0) (V ((0 + 1 : ℕ) : Ordinal)) := by
    rw [hsucc 0 (V 0)]
    intro y hy
    exact absurd hy (h0 y)
  have h2 : E (V 0) (V Ordinal.omega0) := hom (0 + 1) (V 0) h1
  have h3 := hcard Ordinal.omega0 le_rfl
  rw [Cardinal.mk_eq_zero_iff] at h3
  exact h3.false ⟨V 0, h2⟩
