import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R1.H1 := by
  classical
  intro ρ hρ
  refine ⟨ρ ^ 3 / 32, by positivity, ⌈8 / ρ⌉₊ + 2, ?_⟩
  intro A _ hN T hT pairs
  set n := Fintype.card A with hn
  have hn2 : 2 ≤ n := le_trans (by omega) hN
  have hρn : 8 ≤ ρ * n := by
    have h1 : (8 / ρ : ℝ) ≤ n := by
      have := Nat.le_ceil (8 / ρ)
      have h2 : ((⌈8 / ρ⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
      push_cast at h2; linarith
    rw [div_le_iff₀ hρ] at h1; linarith
  -- adjacency
  let Nb : A → Finset A := fun a => Finset.univ.filter (fun p => ∃ z, (a, p, z) ∈ T)
  let f : A × A → ℕ := fun x =>
    (T.filter (fun e => (∃ z, (e.1, x.1, z) ∈ T) ∧ (∃ z, (e.1, x.2, z) ∈ T))).card
  set k := ⌊ρ * n / 2⌋₊ with hk
  have hk1 : ρ * n / 2 - 1 < k := by
    have := Nat.lt_floor_add_one (ρ * n / 2); linarith
  have hk2 : (k : ℝ) ≤ ρ * n / 2 := Nat.floor_le (by positivity)
  have hk3 : 1 ≤ k := by
    have : (1 : ℝ) < k := by linarith
    exact_mod_cast this.le
  -- identity
  have ident : ∑ x ∈ (Finset.univ : Finset A).offDiag, f x
      = ∑ e ∈ T, (Nb e.1).offDiag.card := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [Nb, Finset.mem_offDiag]
    tauto
  -- low part
  let Tl := T.filter (fun e => (Nb e.1).card < k)
  let Th := T.filter (fun e => ¬ (Nb e.1).card < k)
  have hsplit : Th.card + Tl.card = T.card := by
    have := Finset.card_filter_add_card_filter_not (s := T)
      (fun e => (Nb e.1).card < k)
    simp only [Tl, Th]; omega
  have hlow : Tl.card ≤ k * n := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := Tl) (t := Finset.univ)
      (f := fun e => e.1) (fun _ _ => Finset.mem_univ _) k ?_
    · simpa [hn] using this
    intro a _
    by_cases hne : (Tl.filter (fun e => e.1 = a)).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      simp only [Tl, Finset.mem_filter] at he0
      have hlt : (Nb a).card < k := by rw [← he0.2]; exact he0.1.2
      refine le_trans ?_ hlt.le
      apply Finset.card_le_card_of_injOn (fun e => e.2.1)
      · intro e he
        simp only [Tl, Finset.mem_coe, Finset.mem_filter] at he
        simp only [Nb, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        refine ⟨e.2.2, ?_⟩
        rw [← he.2]; exact he.1.1
      · intro e he e' he' h
        simp only [Tl, Finset.mem_coe, Finset.mem_filter] at he he'
        apply pairs he.1.1 he'.1.1
        simp only at h ⊢
        rw [he.2, he'.2, h]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  -- high part
  have hhigh : Th.card * (k * (k - 1)) ≤ ∑ e ∈ T, (Nb e.1).offDiag.card := by
    calc Th.card * (k * (k - 1)) = ∑ e ∈ Th, k * (k - 1) := by simp
      _ ≤ ∑ e ∈ Th, (Nb e.1).offDiag.card := by
        apply Finset.sum_le_sum
        intro e he
        simp only [Th, Finset.mem_filter, not_lt] at he
        rw [Finset.offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul he.2 (Nat.sub_le_sub_right he.2 1)
      _ ≤ ∑ e ∈ T, (Nb e.1).offDiag.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros; exact Nat.zero_le _
  -- real estimates
  have hTr : ρ * (n : ℝ) ^ 2 ≤ T.card := hT
  have hlowr : (Tl.card : ℝ) ≤ k * n := by exact_mod_cast hlow
  have hsplitr : (Th.card : ℝ) + Tl.card = T.card := by exact_mod_cast hsplit
  have hThr : ρ * (n : ℝ) ^ 2 / 2 ≤ Th.card := by
    have : (k : ℝ) * n ≤ ρ * n / 2 * n :=
      mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg _)
    nlinarith
  have hka : ρ * n / 4 ≤ (k : ℝ) := by linarith
  have hkb : ρ * n / 4 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk3]; push_cast; linarith
  have hsum : ρ ^ 3 / 32 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2
      ≤ ∑ x ∈ (Finset.univ : Finset A).offDiag, (f x : ℝ) := by
    rw [← Nat.cast_sum, ident]
    have h' : ((Th.card * (k * (k - 1)) : ℕ) : ℝ)
        ≤ ((∑ e ∈ T, (Nb e.1).offDiag.card : ℕ) : ℝ) := by exact_mod_cast hhigh
    refine le_trans ?_ h'
    push_cast
    have e1 : 0 ≤ ρ * (n : ℝ) / 4 := by positivity
    have e2 : ρ * (n : ℝ) / 4 * (ρ * n / 4) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) :=
      mul_le_mul hka hkb e1 (by positivity)
    have e3 : ρ * (n : ℝ) ^ 2 / 2 * (ρ * n / 4 * (ρ * n / 4))
        ≤ (Th.card : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
      mul_le_mul hThr e2 (by positivity) (by positivity)
    have : ρ ^ 3 / 32 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2
        = ρ * (n : ℝ) ^ 2 / 2 * (ρ * n / 4 * (ρ * n / 4)) := by ring
    rw [this]
    simpa [Nat.cast_sub hk3] using e3
  -- pigeonhole
  have hne : ((Finset.univ : Finset A).offDiag).Nonempty := by
    have : 1 < Fintype.card A := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
    exact ⟨(a, b), by simp [Finset.mem_offDiag, hab]⟩
  have hcardoff : (((Finset.univ : Finset A).offDiag).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : ((Finset.univ : Finset A).offDiag).card ≤ n ^ 2 := by
      rw [Finset.offDiag_card, Finset.card_univ, ← hn, sq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hle : ∑ x ∈ (Finset.univ : Finset A).offDiag, (ρ ^ 3 / 32 * (n : ℝ) ^ 2)
      ≤ ∑ x ∈ (Finset.univ : Finset A).offDiag, (f x : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans ?_ hsum
    have : 0 ≤ ρ ^ 3 / 32 * (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨x, hx, hfx⟩ := Finset.exists_le_of_sum_le hne hle
  refine ⟨x.1, x.2, (Finset.mem_offDiag.mp hx).2.2, _, Finset.filter_subset _ _, hfx, ?_⟩
  intro e he
  exact (Finset.mem_filter.mp he).2
