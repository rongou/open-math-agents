import OMAStatements.S_mo_359364

open OMA.S_mo_359364

open CategoryTheory Abelian

-- Extension-closed by the two long exact Ext sequences; retracts because x factors through the
-- vanishing Ext group of Y via mk₀ r.i and mk₀ r.r.
theorem OMA.solution : type_of% @OMA.S_mo_359364.main := by
  intro R _ M
  refine ⟨fun S hS h₁ h₃ => ⟨subsingleton_of_forall_eq 0 fun x => ?_, subsingleton_of_forall_eq 0 fun x => ?_⟩,
    fun X Y r h => ⟨subsingleton_of_forall_eq 0 fun x => ?_, subsingleton_of_forall_eq 0 fun x => ?_⟩⟩
  · have := h₁.1
    have := h₃.1
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ M hS x (Subsingleton.elim _ _)
    rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]
  · have := h₁.2
    have := h₃.2
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hS M x (Subsingleton.elim _ _)
    rw [← hy, Subsingleton.elim y 0, Ext.comp_zero]
  · have := h.1
    rw [← Ext.comp_mk₀_id x, ← r.retract, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      Subsingleton.elim (x.comp (Ext.mk₀ r.i) (add_zero 1)) 0, Ext.zero_comp]
  · have := h.2
    rw [← Ext.mk₀_id_comp x, ← r.retract, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      Subsingleton.elim ((Ext.mk₀ r.r).comp x (zero_add 1)) 0, Ext.comp_zero]
