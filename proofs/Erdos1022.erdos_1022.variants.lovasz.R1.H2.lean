import OMAReductions.R_Erdos1022_erdos_1022_variants_lovasz_R1

-- Step Erdos1022.erdos_1022.variants.lovasz.R1.H2: hypothesis H2 of reduction Erdos1022.erdos_1022.variants.lovasz.R1
-- Credit: @scipher888

theorem OMA.solution : OMA.R_Erdos1022_erdos_1022_variants_lovasz_R1.H2 := by
  intro c hc
  by_contra hgt
  push Not at hgt
  let F : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  have hcard : ∀ A ∈ F, 2 ≤ A.card := by decide
  have hsparse : ∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ) := by
    intro X hX
    have hX1 : 1 ≤ X.card := Finset.Nonempty.card_pos hX
    have hind_le : (F.hypergraphInduce X).card ≤ X.card := by
      by_cases h3 : 3 ≤ X.card
      · calc (F.hypergraphInduce X).card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 3 := by decide
          _ ≤ X.card := h3
      · have hle2 : X.card ≤ 2 := by omega
        by_cases h2 : X.card = 2
        · -- A 2-element set contains at most one 2-element subset
          have hsub1 : (F.hypergraphInduce X).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro A hA B hB
            simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA hB
            have hA2 : A.card = 2 := by
              have hge := hcard A hA.1
              have hle := Finset.card_le_card hA.2
              omega
            have hB2 : B.card = 2 := by
              have hge := hcard B hB.1
              have hle := Finset.card_le_card hB.2
              omega
            have hAX : A = X := Finset.eq_of_subset_of_card_le hA.2 (by omega)
            have hBX : B = X := Finset.eq_of_subset_of_card_le hB.2 (by omega)
            exact hAX.trans hBX.symm
          omega
        · have hXeq1 : X.card = 1 := by omega
          have hemp : F.hypergraphInduce X = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro A hA
            simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
            have := hcard A hA.1
            have := Finset.card_le_card hA.2
            omega
          rw [hemp]; simp
    have hle_real : ((F.hypergraphInduce X).card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hind_le
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hB : F.HasPropertyB := hc F hcard hsparse
  obtain ⟨f, hf⟩ := hB
  have h01 := hf {0, 1} (by decide)
  have h12 := hf {1, 2} (by decide)
  have h02 := hf {0, 2} (by decide)
  have hne01 : f 0 ≠ f 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h01
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hxy
  have hne12 : f 1 ≠ f 2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hxy
  have hne02 : f 0 ≠ f 2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h02
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hxy
  omega
