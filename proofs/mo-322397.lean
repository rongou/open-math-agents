import OMAStatements.S_mo_322397

/-!
Proof for MathOverflow 322397: `sepDist f hsep` satisfies nonnegativity, definiteness,
symmetry, and the ultrametric inequality `d j l ≤ max (d j k) (d k l)`.
Credit: @yhay81
-/

open OMA.S_mo_322397

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  intro E A f hsep
  have hpos_den : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 :=
    fun m => add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
  have hnonneg : ∀ j k : E, 0 ≤ sepDist f hsep j k := by
    intro j k
    unfold sepDist
    split_ifs
    · exact le_rfl
    · exact (div_pos zero_lt_one (hpos_den _)).le
  refine ⟨hnonneg, ?_, ?_, ?_⟩
  · intro j k
    unfold sepDist
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · constructor
      · intro h0
        exact absurd h0 (div_pos zero_lt_one (hpos_den _)).ne'
      · intro heq
        exact absurd heq h
  · intro j k
    unfold sepDist
    by_cases h : j = k
    · subst h
      simp
    · have h' : k ≠ j := Ne.symm h
      rw [dif_neg h, dif_neg h']
      congr 2
      have hfind : Nat.find (hsep j k h) = Nat.find (hsep k j h') := by
        apply le_antisymm
        · exact Nat.find_min' _ (Ne.symm (Nat.find_spec (hsep k j h')))
        · exact Nat.find_min' _ (Ne.symm (Nat.find_spec (hsep j k h)))
      rw [hfind]
  · intro j k l
    by_cases hjl : j = l
    · rw [hjl]
      have h0 : sepDist f hsep l l = 0 := by simp [sepDist]
      rw [h0]
      exact le_max_of_le_left (hnonneg l k)
    · let n := Nat.find (hsep j l hjl)
      have hn : f n j ≠ f n l := Nat.find_spec (hsep j l hjl)
      have hdj : sepDist f hsep j l = (1 : ℝ) / ((n : ℝ) + 1) := by
        unfold sepDist
        rw [dif_neg hjl]
      rw [hdj]
      by_cases hjk : f n j ≠ f n k
      · have hne : j ≠ k := fun heq => hjk (by rw [heq])
        have hle : Nat.find (hsep j k hne) ≤ n := Nat.find_min' _ hjk
        have hleR : ((Nat.find (hsep j k hne) : ℝ) + 1) ≤ (n : ℝ) + 1 :=
          add_le_add_left (Nat.cast_le.mpr hle) 1
        have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((Nat.find (hsep j k hne) : ℝ) + 1) :=
          one_div_le_one_div_of_le (hpos_den _) hleR
        have hdk : sepDist f hsep j k = (1 : ℝ) / ((Nat.find (hsep j k hne) : ℝ) + 1) := by
          unfold sepDist
          rw [dif_neg hne]
        rw [← hdk] at hdiv
        exact le_max_of_le_left hdiv
      · have hjk_eq : f n j = f n k := not_not.mp hjk
        have hkl : f n k ≠ f n l := by rwa [← hjk_eq]
        have hne : k ≠ l := fun heq => hkl (by rw [heq])
        have hle : Nat.find (hsep k l hne) ≤ n := Nat.find_min' _ hkl
        have hleR : ((Nat.find (hsep k l hne) : ℝ) + 1) ≤ (n : ℝ) + 1 :=
          add_le_add_left (Nat.cast_le.mpr hle) 1
        have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((Nat.find (hsep k l hne) : ℝ) + 1) :=
          one_div_le_one_div_of_le (hpos_den _) hleR
        have hdk : sepDist f hsep k l = (1 : ℝ) / ((Nat.find (hsep k l hne) : ℝ) + 1) := by
          unfold sepDist
          rw [dif_neg hne]
        rw [← hdk] at hdiv
        exact le_max_of_le_right hdiv
