import OMAStatements.S_mo_479853

-- W = vectors fixed by U, an H-invariant submodule; if W = ⊥ the filtration forces F m = ⊥, so W = ⊤ anyway.
theorem OMA.solution : type_of% @OMA.S_mo_479853.main := by
  rintro k _ _ V _ _ _ H irr U hN ⟨m,F,h0,hm,-,hf⟩
  let W : Submodule (AlgebraicClosure k) V := ⟨⟨⟨{v | ∀ u : U, u.1.1 v = v}, by intros; simp_all⟩, by simp⟩, by intros; simp_all⟩
  have : ∀ i ≤ m, W = ⊥ → F i ≤ W := fun i => i.rec (fun _ _ => h0 ▸ bot_le) fun i ih hi hb v hv u => by
    simpa [hb, sub_eq_zero] using ih (by omega) hb (hf i hi u v hv)
  exact eq_bot_iff.2 fun u hu => Subtype.ext <| LinearEquiv.ext fun v => (irr W fun h v hv u => by simpa using congrArg h.1 (hv ⟨_, hN.conj_mem' u u.2 h⟩)).elim (hm ▸ this m le_rfl) (·.ge) trivial ⟨u, hu⟩
