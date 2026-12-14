import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1
-- Credit: @MatEE404
-- H1 := a point set with distinct x-coordinates splits into k consecutive blocks with at most
-- eps|S|^2 pairs inside blocks.
-- Proof: k = ceil(1/eps) + 1. Let r(p) be the number of points left of p and put p into block
-- r(p)k/n. Ranks are distinct and increasing in x, so blocks are consecutive. The ranks in one
-- block lie in an interval of length less than n/k, hence k(m_i - 1) < n for a block of size
-- m_i, and 2k * sum C(m_i,2) <= sum m_i * n = n^2 <= 2 eps k n^2 / 2.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈1 / ε⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨k, by omega, 1, ?_⟩
  intro S hN hinj
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn]
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  let r : ℝ² → ℕ := fun p => (S.filter (fun q => q 0 < p 0)).card
  let g : ℝ² → ℕ := fun p => r p * k / n
  have hr_lt : ∀ p ∈ S, r p < n := by
    intro p hp
    rw [hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨p, hp, by simp⟩
  have hg_lt : ∀ p ∈ S, g p < k := by
    intro p hp
    apply Nat.div_lt_of_lt_mul
    have := hr_lt p hp
    nlinarith
  have hr_strict : ∀ p ∈ S, ∀ q : ℝ², p 0 < q 0 → r p < r q := by
    intro p hp q hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun s hs => by
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, lt_trans hs.2 hlt⟩)]
    exact ⟨p, by simp [hp, hlt], by simp⟩
  have hr_mono : ∀ p ∈ S, ∀ q ∈ S, r p < r q → p 0 < q 0 := by
    intro p hp q hq h
    by_contra hc
    push Not at hc
    rcases lt_or_eq_of_le hc with hc | hc
    · have := hr_strict q hq p hc
      omega
    · rw [hinj q hq p hp hc] at h
      exact lt_irrefl _ h
  have hr_inj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    by_contra hpq
    have hx : p 0 ≠ q 0 := fun h' => hpq (hinj p hp q hq h')
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have := hr_strict p hp q hlt
      omega
    · have := hr_strict q hq p hlt
      omega
  let P : Fin k → Finset ℝ² := fun i => S.filter (fun p => g p = i.val)
  have hblock : ∀ i : Fin k, k * ((P i).card - 1) < n := by
    intro i
    rcases (P i).eq_empty_or_nonempty with h | hne
    · rw [h]
      simpa using hn0
    · have hR : ((P i).image r).card = (P i).card := by
        apply Finset.card_image_of_injOn
        intro p hp q hq h
        exact hr_inj p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
      have hRne : ((P i).image r).Nonempty := hne.image r
      obtain ⟨a, ha_def⟩ : ∃ a, a = ((P i).image r).min' hRne := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b, b = ((P i).image r).max' hRne := ⟨_, rfl⟩
      have hRsub : (P i).image r ⊆ Finset.Icc a b := by
        intro x hx
        rw [Finset.mem_Icc, ha_def, hb_def]
        exact ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
      have hcard : ((P i).image r).card ≤ b + 1 - a := by
        have := Finset.card_le_card hRsub
        simpa using this
      have hgi : ∀ x ∈ (P i).image r, x * k / n = (i : ℕ) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_filter.1 hp).2
      have ha : a * k / n = (i : ℕ) := hgi a (by rw [ha_def]; exact Finset.min'_mem _ _)
      have hb : b * k / n = (i : ℕ) := hgi b (by rw [hb_def]; exact Finset.max'_mem _ _)
      have h1 : (i : ℕ) * n ≤ a * k := by rw [← ha]; exact Nat.div_mul_le_self _ _
      have h2 : b * k < (i : ℕ) * n + n := by rw [← hb]; exact Nat.lt_div_mul_add hn0
      have hab : a ≤ b := by
        rw [ha_def, hb_def]
        exact Finset.min'_le _ _ (Finset.max'_mem _ _)
      have h3 : (b - a) * k = b * k - a * k := Nat.sub_mul _ _ _
      rw [← hR]
      have h4 : k * (((P i).image r).card - 1) ≤ k * (b - a) := Nat.mul_le_mul_left _ (by omega)
      have h5 : k * (b - a) = (b - a) * k := mul_comm _ _
      omega
  have hsumP : ∑ i : Fin k, (P i).card = n := by
    have e1 : ∑ i : Fin k, (P i).card =
        ∑ j ∈ Finset.range k, (S.filter (fun p => g p = j)).card :=
      Fin.sum_univ_eq_sum_range (fun j => (S.filter (fun p => g p = j)).card) k
    rw [e1, hn]
    exact (Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_range.2 (hg_lt p hp))).symm
  have hX : 2 * k * ∑ i : Fin k, (P i).card.choose 2 ≤ n * n := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin k, 2 * k * (P i).card.choose 2 ≤ ∑ i : Fin k, (P i).card * n := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : (P i).card.choose 2 * 2 ≤ (P i).card * ((P i).card - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.div_mul_le_self _ _
          have h2 := hblock i
          calc 2 * k * (P i).card.choose 2 = k * ((P i).card.choose 2 * 2) := by ring
            _ ≤ k * ((P i).card * ((P i).card - 1)) := Nat.mul_le_mul_left _ h1
            _ = (P i).card * (k * ((P i).card - 1)) := by ring
            _ ≤ (P i).card * n := Nat.mul_le_mul_left _ h2.le
      _ = n * n := by rw [← Finset.sum_mul, hsumP]
  refine ⟨P, fun i => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨⟨g p, hg_lt p hp⟩, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  · intro i j hij p hp q hq
    have hp' := Finset.mem_filter.1 hp
    have hq' := Finset.mem_filter.1 hq
    apply hr_mono p hp'.1 q hq'.1
    by_contra hc
    push Not at hc
    have hgg : g q ≤ g p := Nat.div_le_div_right (Nat.mul_le_mul_right k hc)
    have hij' : (i : ℕ) < j := hij
    have e1 : g p = (i : ℕ) := hp'.2
    have e2 : g q = (j : ℕ) := hq'.2
    omega
  · have hk1 : 1 ≤ ε * k := by
      have hc := Nat.le_ceil (1 / ε)
      have hkr : (k : ℝ) = ⌈1 / ε⌉₊ + 1 := by rw [hk]; push_cast; ring
      have he : ε * (1 / ε) = 1 := by field_simp
      rw [hkr]
      nlinarith
    have hXr : (2 * k : ℝ) * (∑ i : Fin k, (((P i).card.choose 2 : ℕ) : ℝ)) ≤ (n : ℝ) * n := by
      exact_mod_cast hX
    have hX0 : 0 ≤ ∑ i : Fin k, (((P i).card.choose 2 : ℕ) : ℝ) :=
      Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hXr hε.le, mul_nonneg (sub_nonneg.2 hk1) hX0]
