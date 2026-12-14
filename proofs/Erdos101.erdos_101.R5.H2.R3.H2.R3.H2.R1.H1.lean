import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R3.H2.R3.H2.R1
-- H1 := a dense family of quadruples has a dense fibre over the last two coordinates.
-- Proof: pigeonhole over the |V|^2 values of (f 2, f 3); on a fibre, f is determined by (f 0, f 1).

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1.H1 := by
  intro α V F η hV hF hη
  have hmap : ∀ f ∈ F, (f 2, f 3) ∈ V ×ˢ V := fun f hf => Finset.mem_product.2 ⟨hF f hf 2, hF f hf 3⟩
  have hne : (V ×ˢ V).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hV
    exact ⟨(x, x), Finset.mem_product.2 ⟨hx, hx⟩⟩
  have hb : (V ×ˢ V).card • (η * (V.card : ℝ) ^ 2) ≤ (F.card : ℝ) := by
    rw [nsmul_eq_mul, Finset.card_product]; push_cast; nlinarith
  obtain ⟨⟨a, b⟩, hab, hle⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hne hb
  obtain ⟨ha, hb'⟩ := Finset.mem_product.1 hab
  refine ⟨a, ha, b, hb', (F.filter fun f => (f 2, f 3) = (a, b)).image (fun f => (f 0, f 1)), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hle
    · intro f hf g hg hfg
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Prod.mk.injEq] at hf hg hfg
      funext i
      fin_cases i
      · exact hfg.1
      · exact hfg.2
      · exact hf.2.1.trans hg.2.1.symm
      · exact hf.2.2.trans hg.2.2.symm
  · intro e he
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at he
    obtain ⟨f, ⟨hfF, h2, h3⟩, rfl⟩ := he
    exact ⟨f, hfF, h2, h3, rfl, rfl⟩
