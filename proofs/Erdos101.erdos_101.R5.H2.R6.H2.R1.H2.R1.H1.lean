import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1.H1 := by
  intro η hη P L hL4 hLcard
  have hpeel : ∀ (k : ℕ) (U A : Finset (ℝ × ℝ)),
      U.card = k → U ⊆ P → A ⊆ L →
      (∀ l ∈ A, (U.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (L.card : ℝ) ≤ (A.card : ℝ) + ((P.card - U.card : ℕ) : ℝ) * ((η / 2) * (P.card : ℝ)) →
      ∃ U' A' : Finset (ℝ × ℝ),
        U' ⊆ P ∧ A' ⊆ L ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
        (∀ l ∈ A', (U'.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ U', (η / 2) * (P.card : ℝ) ≤ ((A'.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U A hUk hUP hAL hA4 hinv
      by_cases hgood : ∀ p ∈ U, (η / 2) * (P.card : ℝ) ≤ ((A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ)
      · refine ⟨U, A, hUP, hAL, ?_, hA4, hgood⟩
        have hsub_le : ((P.card - U.card : ℕ) : ℝ) ≤ (P.card : ℝ) := by
          exact_mod_cast Nat.sub_le P.card U.card
        have hmul : ((P.card - U.card : ℕ) : ℝ) * ((η / 2) * (P.card : ℝ)) ≤ (P.card : ℝ) * ((η / 2) * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hsub_le (by positivity)
        nlinarith
      · push Not at hgood
        obtain ⟨p₀, hp₀U, hdeg_lt⟩ := hgood
        set U' : Finset (ℝ × ℝ) := U.erase p₀
        set A' : Finset (ℝ × ℝ) := A.filter (fun l => ¬ (p₀.2 = l.1 * p₀.1 + l.2))
        have hU'card : U'.card = k - 1 := by
          dsimp only [U']
          rw [Finset.card_erase_of_mem hp₀U, hUk]
        have hU'lt : U'.card < k := by
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨p₀, hp₀U⟩
          omega
        have hA'4 : ∀ l ∈ A', (U'.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4 := by
          intro l hl
          have hlA : l ∈ A := (Finset.mem_filter.mp hl).1
          have hlne : ¬ (p₀.2 = l.1 * p₀.1 + l.2) := (Finset.mem_filter.mp hl).2
          have heq : U'.filter (fun p => p.2 = l.1 * p.1 + l.2) = U.filter (fun p => p.2 = l.1 * p.1 + l.2) := by
            ext p
            simp only [U', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hpU⟩, hpL⟩; exact ⟨hpU, hpL⟩
            · rintro ⟨hpU, hpL⟩
              refine ⟨⟨?_, hpU⟩, hpL⟩
              intro hpp; subst hpp; exact hlne hpL
          rw [heq]
          exact hA4 l hlA
        have hA_split : (A'.card : ℝ) + ((A.filter (fun l => p₀.2 = l.1 * p₀.1 + l.2)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast (by
            simpa [A', add_comm] using Finset.card_filter_add_card_filter_not
              (s := A) (p := fun l => p₀.2 = l.1 * p₀.1 + l.2))
        have hU_leP : U.card ≤ P.card := Finset.card_le_card hUP
        have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p₀, hp₀U⟩
        have hdiff_eq : ((P.card - U'.card : ℕ) : ℝ) = ((P.card - U.card : ℕ) : ℝ) + 1 := by
          have hnat : P.card - U'.card = P.card - U.card + 1 := by omega
          exact_mod_cast hnat
        have hinv' : (L.card : ℝ) ≤ (A'.card : ℝ) + ((P.card - U'.card : ℕ) : ℝ) * ((η / 2) * (P.card : ℝ)) := by
          rw [hdiff_eq]
          linarith
        exact ih U'.card hU'lt U' A' rfl ((Finset.erase_subset p₀ U).trans hUP)
          ((Finset.filter_subset _ A).trans hAL) hA'4 hinv'
  exact hpeel P.card P L rfl (Finset.Subset.refl P) (Finset.Subset.refl L) hL4 (by simp)
