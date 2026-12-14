import OMAStatements.S_mo_426745

-- Each i has a coordinate k i where only i differs from all others (from selecting {i}ᶜ);
-- three Bool values cannot be pairwise distinct, so k is injective. Conversely use indicator codes.
theorem OMA.solution : type_of% @OMA.S_mo_426745.main := fun n m hn => ⟨fun ⟨c, h⟩ => by
    have : ∀ i, ∃ k, ∀ j ≠ i, c j k ≠ c i k := fun i => by
      have ⟨J, v, hv⟩ := h {i}ᶜ
      have ⟨k, hk, hi⟩ : ∃ k ∈ J, c i k ≠ v k := by simpa using hv i
      exact ⟨k, fun j hj => ((hv j).1 hj k hk).trans_ne hi.symm⟩
    choose k hk using this
    exact Fin.le_of_injective k fun i j e => by_contra fun hij =>
      let ⟨z, hzi, hzj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
      (by decide : ∀ a b d : Bool, a ≠ b → a ≠ d → d ≠ b → False) _ _ _ (hk j z hzj) (e ▸ hk i z hzi) (hk j i hij),
  fun hnm => ⟨fun i k => Fin.castLE hnm i == k, fun S => ⟨Fin.castLE hnm '' Sᶜ, ⊥, fun i => by simp [imp_not_comm]⟩⟩⟩
