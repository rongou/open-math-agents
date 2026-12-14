import OMAStatements.S_mo_444956

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  have key : ∀ F : OMA.S_mo_444956.MarkedMap G, ∀ i k n,
      F.mon i k n = (F.mon false i 0)⁻¹ * (F.mon false false 1) ^ n * F.mon false k 0 := by
    intro F i k n
    have hinv : ∀ j, F.mon j false 0 = (F.mon false j 0)⁻¹ := by
      intro j
      have h := F.comp_mon false j false 0 0
      rw [add_zero, F.id_mon] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    have hpow : ∀ n : ℤ, F.mon false false n = (F.mon false false 1) ^ n := by
      intro n
      induction n using Int.induction_on with
      | zero => simp [F.id_mon]
      | succ n ih =>
        rw [F.comp_mon false false false n 1, ih, zpow_add_one]
      | pred n ih =>
        have h := F.comp_mon false false false (-(n:ℤ) - 1) 1
        rw [sub_add_cancel, ih] at h
        rw [zpow_sub_one, h, mul_inv_cancel_right]
    have h1 := F.comp_mon i false k 0 n
    rw [zero_add] at h1
    have h2 := F.comp_mon false false k n 0
    rw [add_zero] at h2
    rw [h1, h2, hinv, hpow n]
    simp only [mul_assoc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro F F' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : F.mon = F'.mon := by
      funext i k n
      rw [key F, key F']
      cases i <;> cases k <;> simp [F.id_mon, F'.id_mon, h1, h2]
    cases F
    cases F'
    simp only at hm
    subst hm
    rfl
  · rintro ⟨a, b⟩
    refine ⟨⟨fun i k n => (if i then b else 1)⁻¹ * a ^ n * (if k then b else 1), ?_, ?_⟩, ?_⟩
    · intro i
      cases i <;> simp
    · intro i j k m n
      simp only [zpow_add]
      group
    · simp
  · intro F
    rw [key F true true 1, zpow_one]
