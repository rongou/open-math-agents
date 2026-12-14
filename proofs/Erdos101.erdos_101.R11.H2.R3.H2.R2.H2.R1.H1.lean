import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  intro δ hδ M
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  refine ⟨M * K, ?_⟩
  intro L V hN hi hfour hV
  set c : ℝ := δ * (L.card : ℝ) / 2 with hc
  let Bf : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) := fun A =>
    V.filter (fun p => (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4)
  let Φ : Finset (ℝ × ℝ) → ℝ := fun A => ((Bf A).card : ℝ) - c * (A.card : ℝ)
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image L.powerset Φ
    ⟨L, Finset.mem_powerset_self L⟩
  have hAL : A ⊆ L := Finset.mem_powerset.mp hAmem
  have hBL : Bf L = V := Finset.filter_true_of_mem hfour
  have hΦ : Φ L ≤ Φ A := hAmax L (Finset.mem_powerset_self L)
  simp only [Φ, hBL] at hΦ
  -- upper bound |B(A)| ≤ |A|^2
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q =>
    ((q.2.2 - q.1.2) / (q.1.1 - q.2.1), q.1.1 * ((q.2.2 - q.1.2) / (q.1.1 - q.2.1)) + q.1.2)
  have hsub : Bf A ⊆ (A ×ˢ A).image g := by
    intro p hp
    simp only [Bf, Finset.mem_filter] at hp
    have h1 : 1 < (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card := by omega
    obtain ⟨l, hl, m, hm, hlm⟩ := Finset.one_lt_card.mp h1
    rw [Finset.mem_filter] at hl hm
    have hs : l.1 ≠ m.1 := fun h => hlm (hi (hAL hl.1) (hAL hm.1) h)
    have hs' : l.1 - m.1 ≠ 0 := sub_ne_zero.mpr hs
    have hx : (m.2 - l.2) / (l.1 - m.1) = p.1 := by
      rw [div_eq_iff hs']; linarith [hl.2, hm.2]
    rw [Finset.mem_image]
    refine ⟨(l, m), Finset.mem_product.mpr ⟨hl.1, hm.1⟩, ?_⟩
    simp only [g, hx]
    ext
    · rfl
    · simp only; linarith [hl.2]
  have hup : ((Bf A).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product] at this
    have : ((Bf A).card : ℝ) ≤ ((A.card * A.card : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  have hLA : (A.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hAL
  have hc0 : 0 ≤ c := by positivity
  refine ⟨A, Bf A, hAL, ?_, Finset.filter_subset _ _, ?_, ?_⟩
  · -- size
    have hLc : ((M * K : ℕ) : ℝ) ≤ L.card := by exact_mod_cast hN
    push_cast at hLc
    have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
    have hδK : 2 < δ * K := by rwa [div_lt_iff₀ hδ, mul_comm] at hK
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have key : (M : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 := by
      have e1 : δ * (L.card : ℝ) ^ 2 / 2 ≤ (A.card : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hc0 (Nat.cast_nonneg (α := ℝ) A.card)]
      have e2 : ((M : ℝ) * K) ^ 2 ≤ (L.card : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hLc
      have e3 : (M : ℝ) ^ 2 ≤ δ * ((M : ℝ) * K) ^ 2 / 2 := by
        have : (M : ℝ) ^ 2 * 1 ≤ (M : ℝ) ^ 2 * (δ * K * K / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hK1 : (1 : ℝ) ≤ K := by
            have : 0 < K := by exact_mod_cast hK0
            exact_mod_cast this
          nlinarith
        nlinarith
      nlinarith
    have : (M : ℝ) ≤ A.card := by
      nlinarith [sq_nonneg ((M : ℝ) - A.card), sq_nonneg ((M : ℝ) + A.card),
        Nat.cast_nonneg (α := ℝ) A.card]
    exact_mod_cast this
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro l hl
    have hmax := hAmax (A.erase l) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hAL))
    simp only [Φ] at hmax
    rw [Finset.card_erase_of_mem hl] at hmax
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨l, hl⟩
    push_cast [hA1] at hmax
    have hcov : Bf A ⊆ Bf (A.erase l) ∪ (Bf A).filter (fun p => p.2 = l.1 * p.1 + l.2) := by
      intro p hp
      by_cases hpl : p.2 = l.1 * p.1 + l.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpl⟩)
      · apply Finset.mem_union_left
        simp only [Bf, Finset.mem_filter] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        · exact hp.2
        · intro h; exact hpl (Finset.mem_filter.mp h).2
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hcardR : ((Bf A).card : ℝ) ≤ (Bf (A.erase l)).card +
        ((Bf A).filter (fun p => p.2 = l.1 * p.1 + l.2)).card := by exact_mod_cast hcard
    have : δ * (A.card : ℝ) / 2 ≤ c := by
      rw [hc]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hLA hδ.le
    linarith
