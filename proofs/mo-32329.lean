import OMAStatements.S_mo_32329

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  intro S
  dsimp only
  set e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  constructor
  · intro heven
    let S₁ : Finset ℕ := (Finset.univ.filter fun i : Fin S.card => i.val % 2 = 0).image e
    let S₂ : Finset ℕ := (Finset.univ.filter fun i : Fin S.card => i.val % 2 = 1).image e
    refine ⟨S₁, S₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨i, hi, rfl⟩
      rcases hx2 with ⟨j, hj, hji⟩
      have hij : j = i := e.injective hji
      subst hij
      omega
    · ext x
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
        · exact S.orderEmbOfFin_mem rfl i
        · exact S.orderEmbOfFin_mem rfl i
      · intro hx
        have hr : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        rcases hr with ⟨i, rfl⟩
        rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
        · exact Or.inl ⟨i, h0, rfl⟩
        · exact Or.inr ⟨i, h1, rfl⟩
    · intro hpos
      simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨0, hpos⟩, by simp, rfl⟩
    · intro hpos
      simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨k, hk⟩ := heven
      refine ⟨⟨S.card - 1, Nat.sub_lt hpos Nat.one_pos⟩, ?_, rfl⟩
      dsimp only
      omega
    · intro i hi
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hje⟩
        have hji : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := e.injective hje
        subst hji
        refine ⟨⟨i + 1, hi⟩, ?_, rfl⟩
        dsimp only at hj ⊢
        omega
      · rintro ⟨j, hj, hje⟩
        have hji : j = ⟨i + 1, hi⟩ := e.injective hje
        subst hji
        refine ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ?_, rfl⟩
        dsimp only at hj ⊢
        omega
  · rintro ⟨S₁, S₂, hdisj, hunion, hfirst, hlast, halt⟩
    by_cases hpos : 0 < S.card
    · have hmem : ∀ (i : ℕ) (hi : i < S.card), e ⟨i, hi⟩ ∈ S₁ ∨ e ⟨i, hi⟩ ∈ S₂ := by
        intro i hi
        have hx : e ⟨i, hi⟩ ∈ S₁ ∪ S₂ := by
          rw [hunion]
          exact S.orderEmbOfFin_mem rfl ⟨i, hi⟩
        exact Finset.mem_union.mp hx
      have hpar : ∀ (i : ℕ) (hi : i < S.card), e ⟨i, hi⟩ ∈ S₁ ↔ i % 2 = 0 := by
        intro i
        induction i with
        | zero =>
          intro hi
          simp [hfirst hi]
        | succ k ih =>
          intro hk
          have hk' : k < S.card := Nat.lt_of_succ_lt hk
          have h1 := ih hk'
          have h2 := halt k hk
          have hnot : ¬ (e ⟨k + 1, hk⟩ ∈ S₁ ∧ e ⟨k + 1, hk⟩ ∈ S₂) := by
            rintro ⟨ha, hb⟩
            exact Finset.disjoint_left.mp hdisj ha hb
          have hor := hmem (k + 1) hk
          constructor
          · intro hS1
            have hnotS2 : e ⟨k + 1, hk⟩ ∉ S₂ := fun hS2 => hnot ⟨hS1, hS2⟩
            have hnotk : e ⟨k, hk'⟩ ∉ S₁ := fun hkS1 => hnotS2 (h2.mp hkS1)
            have hk_odd : k % 2 ≠ 0 := fun hk0 => hnotk (h1.mpr hk0)
            omega
          · intro hk1_even
            have hk_odd : k % 2 ≠ 0 := by omega
            have hnotk : e ⟨k, hk'⟩ ∉ S₁ := fun hkS1 => hk_odd (h1.mp hkS1)
            have hnotS2 : e ⟨k + 1, hk⟩ ∉ S₂ := fun hS2 => hnotk (h2.mpr hS2)
            exact hor.resolve_right hnotS2
      have hlast2 : e ⟨S.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ ∈ S₂ := hlast hpos
      have hlast_not1 : e ⟨S.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ ∉ S₁ :=
        fun h1 => Finset.disjoint_left.mp hdisj h1 hlast2
      have hodd : (S.card - 1) % 2 ≠ 0 := fun h0 =>
        hlast_not1 ((hpar (S.card - 1) (Nat.sub_lt hpos Nat.one_pos)).mpr h0)
      rw [Nat.even_iff]
      omega
    · have h0 : S.card = 0 := by omega
      rw [h0]
      exact ⟨0, rfl⟩
