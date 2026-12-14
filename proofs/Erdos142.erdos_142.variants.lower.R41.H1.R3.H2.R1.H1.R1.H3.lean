import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1.H3 := by
  intro A
  have key : Finset.addEnergy A A ≤ A.card ^ 3 := by
    unfold Finset.addEnergy
    calc _ ≤ (A ×ˢ A ×ˢ A).card := by
          apply Finset.card_le_card_of_injOn (fun x => (x.1.1, x.1.2, x.2.1))
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe,
              Finset.mem_product, Set.mem_setOf_eq] at hx
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product]
            exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1⟩
          · rintro ⟨⟨a, b⟩, c, d⟩ hx ⟨⟨a', b'⟩, c', d'⟩ hy hxy
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe,
              Finset.mem_product, Set.mem_setOf_eq] at hx hy
            simp only [Prod.mk.injEq] at hxy
            obtain ⟨rfl, rfl, rfl⟩ := hxy
            have hd : d = d' := by omega
            subst hd
            rfl
      _ = A.card ^ 3 := by
          rw [Finset.card_product, Finset.card_product]
          ring
  exact_mod_cast key
