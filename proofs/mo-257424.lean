import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g ex
  have eqr : LinearMap.ker g = LinearMap.range f := ex.linearMap_ker_eq
  have exact' : Function.Exact (LinearMap.ker g).subtype g.rangeRestrict := by
    intro x
    simpa [Subtype.ext_iff]
  have add := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    (Submodule.subtype_injective _) g.surjective_rangeRestrict exact'
  have left := Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have right := Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  rw [eqr] at add
  have le : Module.length R (Fin b → R) ≤
      Module.length R (Fin a → R) + Module.length R (Fin c → R) :=
    add.trans_le (add_le_add left right)
  simp only [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at le
  have hpos : 0 < Module.length R R := Module.length_pos
  have htop : Module.length R R ≠ ⊤ := Module.length_ne_top
  lift Module.length R R to ℕ using htop with k hk
  norm_cast at le hpos
  nlinarith
