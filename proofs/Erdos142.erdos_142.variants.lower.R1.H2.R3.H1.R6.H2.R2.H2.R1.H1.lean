import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1.H1 := by
  intro S k
  constructor
  · intro hfree
    by_cases hk : k ≤ 1
    · exact Or.inl hk
    · right
      rintro ⟨a, d, hd, hmem⟩
      set t : Set ℕ := {x | ∃ (i : ℕ) (_ : (i : ℕ∞) < k), a + i * d = x}
      have ht_sub : t ⊆ S := by
        rintro x ⟨i, hi, rfl⟩
        exact hmem i hi
      have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
        intro i j hij
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
      have ht_img : t = (fun i : ℕ => a + i * d) '' {i : ℕ | (i : ℕ∞) < k} := by
        ext x; simp [t]
      have hcard : ENat.card t = k := by
        rw [ENat.card_coe_set_eq, ht_img, hinj.encard_image]
        cases k with
        | top =>
          have huniv : {i : ℕ | (i : ℕ∞) < ⊤} = Set.univ := by
            ext i; simp [WithTop.coe_lt_top]
          rw [huniv, Set.encard_univ, ENat.card_eq_top_of_infinite]
        | coe m =>
          have hr : {i : ℕ | (i : ℕ∞) < (m : ℕ∞)} = ((Finset.range m : Finset ℕ) : Set ℕ) := by
            ext i; simp
          rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
      have ht_ap : t.IsAPOfLength k := ⟨a, d, hcard, by simp [t]⟩
      exact hk (hfree t ht_sub ht_ap)
  · rintro (hk | hno) t ht_sub ⟨a, d, hcard, hteq⟩
    · exact hk
    · by_contra hk
      have hk1 : 1 < k := lt_of_not_ge hk
      have hd0 : 0 < d := by
        by_contra hd
        have hd_eq : d = 0 := by omega
        subst hd_eq
        have ht_le : t ⊆ {a} := by
          rw [hteq]
          rintro x ⟨i, _, rfl⟩
          simp
        have hle1 : ENat.card t ≤ 1 := by
          rw [ENat.card_coe_set_eq]
          exact le_trans (Set.encard_le_encard ht_le) (by simp)
        rw [hcard] at hle1
        exact not_lt_of_ge hle1 hk1
      apply hno
      refine ⟨a, d, hd0, fun i hi => ?_⟩
      apply ht_sub
      rw [hteq]
      exact ⟨i, hi, by simp⟩
