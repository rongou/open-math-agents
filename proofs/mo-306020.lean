import OMAStatements.S_mo_306020

theorem OMA.solution : type_of% @OMA.S_mo_306020.main := by
  constructor
  · intro n m μ hμ d r hsum hr0 hbound
    have hpos_r : (0 : ℝ) < ((∑ j : Fin m, r j : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have hex : ∃ j₀ : Fin m, 0 < r j₀ := by
      by_contra h
      push Not at h
      have hzero : ∑ j : Fin m, r j = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.le_zero.mp (h j))
      omega
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), d j ≤ (0 : ℝ) := by
      intro j _
      by_cases hj : r j = 0
      · rw [hr0 j hj]
      · have hjpos : 0 < r j := Nat.pos_of_ne_zero hj
        obtain ⟨k, l, hkl, hle'⟩ := hbound j hjpos
        have hneg : μ l - μ k < 0 := sub_neg.mpr (hμ hkl)
        have hrpos : (0 : ℝ) < (r j : ℝ) := by exact_mod_cast hjpos
        have hdneg : d j / (r j : ℝ) < 0 := lt_of_le_of_lt hle' hneg
        have : d j < 0 := by simpa using (div_lt_iff₀ hrpos).mp hdneg
        exact this.le
    obtain ⟨j₀, hj₀pos⟩ := hex
    have hj₀neg : d j₀ < 0 := by
      obtain ⟨k, l, hkl, hle'⟩ := hbound j₀ hj₀pos
      have hneg : μ l - μ k < 0 := sub_neg.mpr (hμ hkl)
      have hrpos : (0 : ℝ) < (r j₀ : ℝ) := by exact_mod_cast hj₀pos
      have hdneg : d j₀ / (r j₀ : ℝ) < 0 := lt_of_le_of_lt hle' hneg
      simpa using (div_lt_iff₀ hrpos).mp hdneg
    have hsum_neg : ∑ j : Fin m, d j < 0 := by
      have hlt : ∑ j : Fin m, d j < ∑ _j : Fin m, (0 : ℝ) :=
        Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hj₀neg⟩
      simpa using hlt
    exact div_neg_of_neg_of_pos hsum_neg hpos_r
  · refine ⟨4, ![(100 : ℝ), 99, 98, 0], ?_, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, rfl, rfl, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
    · norm_num
