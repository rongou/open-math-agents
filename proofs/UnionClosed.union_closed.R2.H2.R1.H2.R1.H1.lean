import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1_H2_R1

-- Proof of UnionClosed.union_closed.R2.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `UnionClosed.union_closed.R2.H2.R1.H2.R1.H1`: proves singleton elimination, Sarvate-Renaud
doubleton elimination, and complete discharge of all ground sizes `m ≤ 5`.
-/

private lemma half_rat_of_two_mul {a b : ℕ} (h : a ≤ 2 * b) :
    (1 / 2 : ℚ) * (a : ℚ) ≤ (b : ℚ) := by
  have hq : (a : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast h
  linarith

private lemma abundant_of_singleton {m : ℕ} {A : Finset (Finset (Fin m))}
    (hU : UnionClosed.IsUnionClosed A) {X : Finset (Fin m)} (hX : X ∈ A) (hX1 : X.card = 1) :
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun W => i ∈ W)).card := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hX1
  refine ⟨a, ?_⟩
  have hinj : (A.filter (fun W => a ∉ W)).card ≤ (A.filter (fun W => a ∈ W)).card := by
    refine Finset.card_le_card_of_injOn (fun W => W ∪ {a}) ?_ ?_
    · intro W hW
      rw [Finset.mem_coe, Finset.mem_filter] at hW ⊢
      exact ⟨hU W hW.1 {a} hX, Finset.mem_union_right W (Finset.mem_singleton_self a)⟩
    · intro W₁ hW₁ W₂ hW₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hW₁ hW₂
      ext z
      by_cases hza : z = a
      · subst hza; exact iff_of_false hW₁.2 hW₂.2
      · have hz := Finset.ext_iff.mp heq z
        simp only [Finset.mem_union, Finset.mem_singleton, hza, or_false] at hz
        exact hz
  have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun W => a ∈ W)
  omega

private lemma abundant_of_doubleton {m : ℕ} {A : Finset (Finset (Fin m))}
    (hU : UnionClosed.IsUnionClosed A) {X : Finset (Fin m)} (hX : X ∈ A) (hX2 : X.card = 2) :
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun W => i ∈ W)).card := by
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hX2
  have hinj : (A.filter (fun W => a ∉ W ∧ b ∉ W)).card ≤
      (A.filter (fun W => a ∈ W ∧ b ∈ W)).card := by
    refine Finset.card_le_card_of_injOn (fun W => W ∪ {a, b}) ?_ ?_
    · intro W hW
      rw [Finset.mem_coe, Finset.mem_filter] at hW ⊢
      exact ⟨hU W hW.1 {a, b} hX,
        Finset.mem_union_right W (Finset.mem_insert_self a {b}),
        Finset.mem_union_right W (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
    · intro W₁ hW₁ W₂ hW₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hW₁ hW₂
      ext z
      by_cases hza : z = a
      · subst hza; exact iff_of_false hW₁.2.1 hW₂.2.1
      · by_cases hzb : z = b
        · subst hzb; exact iff_of_false hW₁.2.2 hW₂.2.2
        · have hz := Finset.ext_iff.mp heq z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            hza, hzb, or_false] at hz
          exact hz
  have hid : (A.filter (fun W => a ∈ W)).card + (A.filter (fun W => b ∈ W)).card +
      (A.filter (fun W => a ∉ W ∧ b ∉ W)).card =
      A.card + (A.filter (fun W => a ∈ W ∧ b ∈ W)).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hconst : A.card = ∑ _W ∈ A, (1 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro W _
    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> simp [ha, hb]
  by_cases ha : A.card ≤ 2 * (A.filter (fun W => a ∈ W)).card
  · exact ⟨a, ha⟩
  · exact ⟨b, by omega⟩

private lemma double_count_freq {m : ℕ} (A : Finset (Finset (Fin m))) :
    ∑ i : Fin m, (A.filter (fun W => i ∈ W)).card = ∑ W ∈ A, W.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma abundant_of_small_ground {m : ℕ} (hm5 : m ≤ 5) {A : Finset (Finset (Fin m))}
    (hU : UnionClosed.IsUnionClosed A) (hex : ∃ X ∈ A, X ≠ ∅)
    (hno12 : ∀ W ∈ A, W.card ≠ 1 ∧ W.card ≠ 2)
    (hni : ∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) :
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun W => i ∈ W)).card := by
  have hm_pos : 0 < m := by
    obtain ⟨X, _, hXne⟩ := hex
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    apply hXne
    ext i
    exact Fin.elim0 i
  obtain ⟨X, hX, Y, hY, hXY⟩ := hni
  have hnXY : ¬ X ⊆ Y := by
    intro hsub
    have : X ∩ Y = X := Finset.inter_eq_left.mpr hsub
    exact hXY (this.symm ▸ hX)
  have hnYX : ¬ Y ⊆ X := by
    intro hsub
    have : X ∩ Y = Y := Finset.inter_eq_right.mpr hsub
    exact hXY (this.symm ▸ hY)
  have hXne : X ≠ ∅ := fun h => hnXY (h ▸ Finset.empty_subset Y)
  have hYne : Y ≠ ∅ := fun h => hnYX (h ▸ Finset.empty_subset X)
  have hXneY : X ≠ Y := fun h => hnXY (h ▸ Finset.Subset.refl Y)
  let Z : Finset (Fin m) := X ∪ Y
  have hZ : Z ∈ A := hU X hX Y hY
  have hXZ : X ⊂ Z := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hnYX ?_⟩
    rw [heq]
    exact Finset.subset_union_right
  have hZneX : Z ≠ X := hXZ.ne.symm
  have hZneY : Z ≠ Y := by
    intro heq
    apply hnXY
    rw [← heq]
    exact Finset.subset_union_left
  have hZne0 : Z ≠ ∅ := by
    intro h0
    apply hXne
    exact Finset.subset_empty.mp (h0 ▸ Finset.subset_union_left)
  have hX3 : 3 ≤ X.card := by
    have hpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXne)
    have h12 := hno12 X hX
    omega
  have hZ4 : 4 ≤ Z.card := by
    have hlt := Finset.card_lt_card hXZ
    omega
  have hge3 : ∀ W ∈ A, W ≠ ∅ → 3 ≤ W.card := by
    intro W hW hWne
    have hpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWne)
    have h12 := hno12 W hW
    omega
  have hsum_bound : m * A.card ≤ 2 * ∑ W ∈ A, W.card := by
    by_cases hemp : ∅ ∈ A
    · have h4card : 4 ≤ A.card := by
        have hsub : ({∅, X, Y, Z} : Finset (Finset (Fin m))) ⊆ A := by
          intro W hW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hW
          rcases hW with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({∅, X, Y, Z} : Finset (Finset (Fin m))).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hZneY.symm]
          · simp [hXneY, hZneX.symm]
          · simp [hXne.symm, hYne.symm, hZne0.symm]
        exact hc4 ▸ Finset.card_le_card hsub
      have hsplit1 : ∑ W ∈ A.erase ∅, W.card + (∅ : Finset (Fin m)).card = ∑ W ∈ A, W.card :=
        Finset.sum_erase_add A Finset.card hemp
      have hZ_er : Z ∈ A.erase ∅ := Finset.mem_erase.mpr ⟨hZne0, hZ⟩
      have hsplit2 : ∑ W ∈ (A.erase ∅).erase Z, W.card + Z.card = ∑ W ∈ A.erase ∅, W.card :=
        Finset.sum_erase_add (A.erase ∅) Finset.card hZ_er
      have hrest : 3 * ((A.erase ∅).erase Z).card ≤ ∑ W ∈ (A.erase ∅).erase Z, W.card := by
        calc 3 * ((A.erase ∅).erase Z).card
            = ∑ _W ∈ (A.erase ∅).erase Z, (3 : ℕ) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ W ∈ (A.erase ∅).erase Z, W.card := by
                apply Finset.sum_le_sum
                intro W hW
                have hW1 := Finset.mem_erase.mp hW
                have hW2 := Finset.mem_erase.mp hW1.2
                exact hge3 W hW2.2 hW2.1
      have hcard_er : ((A.erase ∅).erase Z).card = A.card - 2 := by
        rw [Finset.card_erase_of_mem hZ_er, Finset.card_erase_of_mem hemp]
        omega
      have hcard0 : (∅ : Finset (Fin m)).card = 0 := Finset.card_empty
      have hsum3 : 3 * (A.card - 2) + 4 ≤ ∑ W ∈ A, W.card := by omega
      have h5A : 5 * A.card ≤ 2 * ∑ W ∈ A, W.card := by omega
      exact le_trans (Nat.mul_le_mul_right A.card hm5) h5A
    · have hsplit : ∑ W ∈ A.erase Z, W.card + Z.card = ∑ W ∈ A, W.card :=
        Finset.sum_erase_add A Finset.card hZ
      have hrest : 3 * (A.erase Z).card ≤ ∑ W ∈ A.erase Z, W.card := by
        calc 3 * (A.erase Z).card
            = ∑ _W ∈ A.erase Z, (3 : ℕ) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ W ∈ A.erase Z, W.card := by
                apply Finset.sum_le_sum
                intro W hW
                have hWm : W ∈ A := (Finset.mem_erase.mp hW).2
                exact hge3 W hWm (fun h0 => hemp (h0 ▸ hWm))
      have hcard_er : (A.erase Z).card = A.card - 1 := Finset.card_erase_of_mem hZ
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨Z, hZ⟩
      have h5A : 5 * A.card ≤ 2 * ∑ W ∈ A, W.card := by omega
      exact le_trans (Nat.mul_le_mul_right A.card hm5) h5A
  by_contra hnone
  have hlt_each : ∀ i : Fin m, 2 * (A.filter (fun W => i ∈ W)).card < A.card := by
    intro i
    by_contra hge
    exact hnone ⟨i, by omega⟩
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hlt_sum : ∑ i : Fin m, 2 * (A.filter (fun W => i ∈ W)).card <
      ∑ _i : Fin m, A.card :=
    Finset.sum_lt_sum_of_nonempty huniv_ne (fun i _ => hlt_each i)
  rw [← Finset.mul_sum, double_count_freq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hlt_sum
  omega

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1.H1 := by
  intro hmain m A hne hU hex hc hni
  by_cases h1 : ∃ X ∈ A, X.card = 1
  · obtain ⟨X, hX, hX1⟩ := h1
    obtain ⟨i, hi⟩ := abundant_of_singleton hU hX hX1
    exact ⟨i, half_rat_of_two_mul hi⟩
  · by_cases h2 : ∃ X ∈ A, X.card = 2
    · obtain ⟨X, hX, hX2⟩ := h2
      obtain ⟨i, hi⟩ := abundant_of_doubleton hU hX hX2
      exact ⟨i, half_rat_of_two_mul hi⟩
    · have hno12 : ∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2 :=
        fun X hX => ⟨fun c1 => h1 ⟨X, hX, c1⟩, fun c2 => h2 ⟨X, hX, c2⟩⟩
      by_cases hm6 : 6 ≤ m
      · obtain ⟨i, hi⟩ := hmain m hm6 A hne hU hex hno12 hc hni
        exact ⟨i, half_rat_of_two_mul hi⟩
      · obtain ⟨i, hi⟩ := abundant_of_small_ground (by omega) hU hex hno12 hni
        exact ⟨i, half_rat_of_two_mul hi⟩
