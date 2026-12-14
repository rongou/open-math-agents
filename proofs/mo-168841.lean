import OMAStatements.S_mo_168841

open OMA.S_mo_168841

private lemma compl_compl_inf {H : Type} [HeytingAlgebra H] (a b : H) :
    (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ := by
  apply le_antisymm
  · exact le_inf (compl_anti (compl_anti inf_le_left)) (compl_anti (compl_anti inf_le_right))
  · rw [le_compl_iff_disjoint_left, disjoint_iff_inf_le]
    have h1 : b ⊓ (a ⊓ b)ᶜ ≤ aᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
      calc
        b ⊓ (a ⊓ b)ᶜ ⊓ a = a ⊓ b ⊓ (a ⊓ b)ᶜ := by ac_rfl
        _ ≤ ⊥ := inf_compl_eq_bot.le
    have h2 : aᶜᶜ ⊓ (a ⊓ b)ᶜ ≤ bᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
      calc
        aᶜᶜ ⊓ (a ⊓ b)ᶜ ⊓ b = aᶜᶜ ⊓ (b ⊓ (a ⊓ b)ᶜ) := by ac_rfl
        _ ≤ aᶜᶜ ⊓ aᶜ := inf_le_inf_left aᶜᶜ h1
        _ ≤ ⊥ := by rw [inf_comm]; exact inf_compl_eq_bot.le
    calc
      (a ⊓ b)ᶜ ⊓ (aᶜᶜ ⊓ bᶜᶜ) = bᶜᶜ ⊓ (aᶜᶜ ⊓ (a ⊓ b)ᶜ) := by ac_rfl
      _ ≤ bᶜᶜ ⊓ bᶜ := inf_le_inf_left bᶜᶜ h2
      _ ≤ ⊥ := by rw [inf_comm]; exact inf_compl_eq_bot.le

theorem OMA.solution : type_of% @OMA.S_mo_168841.main := by
  intro H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨compl_sup, compl_compl_inf a b, compl_compl_compl a⟩
  · exact ⟨by simp, by simp⟩
  · intro a b ha hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [compl_compl_inf, ha, hb]
    · exact compl_compl_compl a
    · simp only [regSup, compl_compl_compl]
    · exact le_sup_left.trans le_compl_compl
    · exact le_sup_right.trans le_compl_compl
    · intro c hc hac hbc
      calc
        regSup a b = (a ⊔ b)ᶜᶜ := rfl
        _ ≤ cᶜᶜ := compl_anti (compl_anti (sup_le hac hbc))
        _ = c := hc
    · simp only [regSup, compl_sup, inf_compl_eq_bot, compl_bot]
    · exact inf_compl_eq_bot
  · intro a b c ha _ _
    simp only [regSup]
    calc
      a ⊓ (b ⊔ c)ᶜᶜ = aᶜᶜ ⊓ (b ⊔ c)ᶜᶜ := by rw [ha]
      _ = (a ⊓ (b ⊔ c))ᶜᶜ := (compl_compl_inf a (b ⊔ c)).symm
      _ = ((a ⊓ b) ⊔ (a ⊓ c))ᶜᶜ := by rw [inf_sup_left]
