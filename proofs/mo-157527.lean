import OMAStatements.S_mo_157527
open OMA.S_mo_157527
theorem mid (S T : Submodule ℂ V) (h : S ≤ T) (n : ℕ)
    (hs : Module.finrank ℂ S ≤ n) (ht : n ≤ Module.finrank ℂ T) :
    ∃ P : Submodule ℂ V, S ≤ P ∧ P ≤ T ∧ Module.finrank ℂ P = n := by
  induction n with
  | zero => exact ⟨S, le_rfl, h, by omega⟩
  | succ n ih =>
    by_cases e : Module.finrank ℂ S = n+1
    · exact ⟨S,le_rfl,h,e⟩
    obtain ⟨P,hP,pT,dp⟩ := ih (by omega) (by omega)
    have lt : P < T := lt_of_le_of_ne pT (by rintro rfl; omega)
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt lt
    exact ⟨P ⊔ Submodule.span ℂ {x}, hP.trans le_sup_left,
      sup_le pT ((Submodule.span_singleton_le_iff_mem x T).2 hx),
      (Submodule.finrank_sup_span_singleton hx').trans (by omega)⟩
theorem lineOf (U : Plane) : ∃ A : Submodule ℂ V, A ≤ U.val ∧ Module.finrank ℂ A = 1 := by
  obtain ⟨A,-,ha,hd⟩ := mid ⊥ U.val bot_le 1 (by simp) (by omega)
  exact ⟨A,ha,hd⟩
theorem pencil (U W : Plane) (A : Submodule ℂ V) (ha : Module.finrank ℂ A = 1) (hu : A ≤ U.val) (hw : A ≤ W.val) : OnPencil U W := by
  have h := Submodule.finrank_mono (le_inf hu hw)
  have d := Submodule.finrank_sup_add_finrank_inf_eq U.val W.val
  obtain ⟨B, hB,-,db⟩ := mid (U.val ⊔ W.val) ⊤ le_top 3 (by omega) (by simp [V])
  exact ⟨A,B,ha,db,hu,le_sup_left.trans hB,hw,le_sup_right.trans hB⟩
theorem OMA.solution : type_of% @OMA.S_mo_157527.main := by
  intro U W
  obtain ⟨A,hu,ha⟩ := lineOf U
  obtain ⟨B,hw,hb⟩ := lineOf W
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  obtain ⟨M,hm,-,hd⟩ := mid (A ⊔ B) ⊤ le_top 2 (by omega) (by simp [V])
  exact ⟨⟨M,hd⟩,pencil U ⟨M,hd⟩ A ha hu (le_sup_left.trans hm),pencil ⟨M,hd⟩ W B hb (le_sup_right.trans hm) hw⟩
