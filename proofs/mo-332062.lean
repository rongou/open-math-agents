import OMAStatements.S_mo_332062

-- Point mass at 0 with eps = 1/2: phi vanishes by simp, while psi is at least 1/2
-- since the K-functional is at least 1 at t = 1 and at most t.
open OMA.S_mo_332062 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, -, h⟩
  have := h (lp.single 1 0 1) 2⁻¹ (fun i => by by_cases i = 0 <;> simp [*]) (fun i j _ => by by_cases j = 0 <;> by_cases i = 0 <;> simp_all) (by simp [lp.norm_single]) (by norm_num) (by norm_num)
  simp [phi, Pi.single_apply] at this
  refine not_lt.2 this (lt_of_lt_of_le (by norm_num) (le_csInf ⟨1, zero_le_one, le_csInf ⟨_, lp.single 1 0 1, 0, by simp, rfl⟩ ?_⟩ fun t ⟨ht, hK⟩ => hK.trans (csInf_le ⟨0, by rintro _ ⟨a, b, -, rfl⟩; positivity⟩ ⟨0, lp.single 2 0 1, by simp, by simp [lp.norm_single]⟩)))
  rintro _ ⟨a, b, hab, rfl⟩
  have := hab 0
  simp at this
  linarith [Real.le_norm_self (a 0), Real.le_norm_self (b 0), lp.norm_apply_le_norm one_ne_zero a 0, lp.norm_apply_le_norm two_ne_zero b 0]
