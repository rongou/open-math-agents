import OMAStatements.S_mo_48164
open OMA.S_mo_48164

-- One anonymous constructor; each conjunct is a short term or a one-line simp/fun_prop call.
theorem OMA.solution : type_of% @OMA.S_mo_48164.main :=
  ⟨fun z => by simp [sigma], by simp [sigma]; fun_prop, inferInstance, differentiable_pow 2,
    (IsAlgClosed.exists_pow_nat_eq · two_pos), fun _ => rfl, fun z => by unfold proj; simp,
    isCoveringMap_npow 2 (by simp), fun ⟨t, ht, _, h⟩ => by
      have a := h 1
      have b := h (-1)
      norm_num [sigma, proj] at a b
      absurd ht.injective (a.trans b.symm)
      norm_num⟩
