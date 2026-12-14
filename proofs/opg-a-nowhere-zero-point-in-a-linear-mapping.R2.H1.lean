import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2

/-!
# Jaeger's nowhere-zero point conjecture, dimension at most 2

Credit: @bigdegenenergy

For `n = 2` take `x₁ = 1`; each row of the invertible matrix excludes at most one value
of `x₀`, so a set of at most three values (including `0`) is excluded, and the field has
at least four elements.
-/

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2.H1 := by
  intro F i1 i2 hF n hn A hA
  classical
  interval_cases n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      by ext i; exact i.elim0⟩
  · refine ⟨fun _ => 1, fun i => A.mulVec (fun _ => 1) i, fun _ => one_ne_zero, ?_, rfl⟩
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hd := hA.ne_zero
    rw [Matrix.det_fin_one] at hd
    simpa [Matrix.mulVec, dotProduct] using hd
  · have hdet := hA.ne_zero
    rw [Matrix.det_fin_two] at hdet
    have key : ∀ a b t : F, (a ≠ 0 ∨ b ≠ 0) → t ≠ -b / a → a * t + b ≠ 0 := by
      intro a b t hab ht h
      by_cases ha : a = 0
      · subst ha
        simp at h
        rcases hab with h' | h'
        · exact h' rfl
        · exact h' h
      · apply ht
        rw [eq_div_iff ha]
        linear_combination h
    have r0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hdet
      rw [hc.1, hc.2]
      ring
    have r1 : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hdet
      rw [hc.1, hc.2]
      ring
    obtain ⟨t, ht⟩ : ∃ t : F, t ∉ ({0, -A 0 1 / A 0 0, -A 1 1 / A 1 0} : Finset F) := by
      by_contra h
      push_neg at h
      have hs : (Finset.univ : Finset F) ⊆ {0, -A 0 1 / A 0 0, -A 1 1 / A 1 0} :=
        fun t _ => h t
      have h1 := Finset.card_le_card hs
      have h2 : ({0, -A 0 1 / A 0 0, -A 1 1 / A 1 0} : Finset F).card ≤ 3 :=
        Finset.card_le_three
      rw [Finset.card_univ] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    obtain ⟨h0, h1, h2⟩ := ht
    refine ⟨![t, 1], ![A 0 0 * t + A 0 1, A 1 0 * t + A 1 1], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using h0
      · simp
    · intro i
      fin_cases i
      · simpa using key _ _ _ r0 h1
      · simpa using key _ _ _ r1 h2
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
