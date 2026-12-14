import OMAStatements.S_mo_120593

open OMA.S_mo_120593

namespace OMA.P_mo_120593

lemma two_dig {N b : ℕ} (hb : 2 ≤ b) (hbN : b ≤ N) (hN : N < b * b) :
    Nat.digits b N = [N % b, N / b] := by
  have h0 : 0 < N := by omega
  rw [Nat.digits_def' (by omega) h0]
  have hq0 : N / b ≠ 0 := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < b)).2 (by omega : 1 * b ≤ N)
    omega
  have hqb : N / b < b := Nat.div_lt_of_lt_mul hN
  rw [Nat.digits_of_lt b (N / b) hq0 hqb]

lemma occ_two {N d b : ℕ} (hb : 2 ≤ b) (hbN : b ≤ N) (hN : N < b * b) :
    occurrences N d b = (if N % b = d then 1 else 0) + (if N / b = d then 1 else 0) := by
  unfold occurrences
  rw [if_neg (by omega), two_dig hb hbN hN]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

lemma occ_large {N d b : ℕ} (hN : 0 < N) (hb : N < b) :
    occurrences N d b = [N].count d := by
  unfold occurrences
  rw [if_neg (by omega), Nat.digits_of_lt b N (by omega) hb]

lemma occ_zero (d b c : ℕ) : occurrences 0 d b = occurrences 0 d c := by
  simp [occurrences]

lemma mem_cand_of_le {N d b : ℕ} (h2 : 2 ≤ b) (h : b ≤ N.sqrt) : b ∈ candidates N d := by
  unfold candidates
  exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨h2, h⟩)

lemma mem_cand_extra {N d b : ℕ} (h2 : 2 ≤ b)
    (h : b = 2 ∨ b = N + 1 ∨ b = N - d ∨ b = N / d ∨ b = N / d - 1) : b ∈ candidates N d := by
  unfold candidates
  apply Finset.mem_union_right
  rw [Finset.mem_filter]
  refine ⟨?_, h2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h

lemma cand_ge {N d c : ℕ} (h : c ∈ candidates N d) : 2 ≤ c := by
  unfold candidates at h
  rcases Finset.mem_union.1 h with h | h
  · exact (Finset.mem_Icc.1 h).1
  · exact (Finset.mem_filter.1 h).2

lemma key (N d b : ℕ) (hb : 2 ≤ b) :
    ∃ c ∈ candidates N d, occurrences N d b ≤ occurrences N d c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨2, mem_cand_extra le_rfl (Or.inl rfl), (occ_zero d b 2).le⟩
  by_cases h1 : b ≤ N.sqrt
  · exact ⟨b, mem_cand_of_le hb h1, le_rfl⟩
  have hbb : N < b * b := Nat.sqrt_lt.1 (by omega)
  by_cases h2 : N < b
  · refine ⟨N + 1, mem_cand_extra (by omega) (Or.inr (Or.inl rfl)), ?_⟩
    rw [occ_large hN h2, occ_large hN (by omega)]
  push_neg at h2
  have hf := occ_two (d := d) hb h2 hbb
  have hdm := Nat.div_add_mod N b
  have hq1 : 1 ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hr : N % b < b := Nat.mod_lt _ (by omega)
  by_cases hr' : N % b = d
  · by_cases hq' : N / b = d
    · have hd : 0 < d := by omega
      have hN' : N = d * (b + 1) := by
        rw [hq', hr'] at hdm
        rw [← hdm]
        ring
      refine ⟨b, mem_cand_extra hb (Or.inr (Or.inr (Or.inr (Or.inr ?_)))), le_rfl⟩
      rw [hN', Nat.mul_div_cancel_left _ hd]
      omega
    · obtain ⟨c, hcdef⟩ : ∃ c, c = b * (N / b) := ⟨_, rfl⟩
      have hbc : b ≤ c := by
        rw [hcdef]
        exact Nat.le_mul_of_pos_right b hq1
      have hNc : N = c + d := by
        rw [hcdef, ← hr']
        exact hdm.symm
      have hcc : b * b ≤ c * c := Nat.mul_le_mul hbc hbc
      refine ⟨c, mem_cand_extra (by omega) (Or.inr (Or.inr (Or.inl (by omega)))), ?_⟩
      rw [hf, occ_two (d := d) (by omega) (by omega) (by omega)]
      have hmod : N % c = d := by
        rw [hNc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos hr', if_neg hq', if_pos hmod]
      omega
  · by_cases hq' : N / b = d
    · have hd : 1 ≤ d := hq' ▸ hq1
      obtain ⟨c, hcdef⟩ : ∃ c, c = N / d := ⟨_, rfl⟩
      have hbc : b ≤ c := by
        rw [hcdef]
        apply (Nat.le_div_iff_mul_le (by omega)).2
        have := Nat.mul_div_le N b
        rw [hq'] at this
        linarith
      have hcN : c ≤ N := by
        rw [hcdef]
        exact Nat.div_le_self N d
      have hcc : b * b ≤ c * c := Nat.mul_le_mul hbc hbc
      have hdiv : N / c = d := by
        apply Nat.div_eq_of_lt_le
        · rw [hcdef]
          exact Nat.mul_div_le N d
        · have h3 := Nat.lt_mul_div_succ N (by omega : 0 < b)
          rw [hq'] at h3
          have h4 : b * (d + 1) ≤ (d + 1) * c := by
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ hbc
          omega
      refine ⟨c, mem_cand_extra (by omega) (Or.inr (Or.inr (Or.inr (Or.inl hcdef)))), ?_⟩
      rw [hf, occ_two (d := d) (by omega) hcN (by omega)]
      rw [if_neg hr', if_pos hq', if_pos hdiv]
      omega
    · refine ⟨2, mem_cand_extra le_rfl (Or.inl rfl), ?_⟩
      rw [hf, if_neg hr', if_neg hq']
      omega

end OMA.P_mo_120593

theorem OMA.solution : type_of% @OMA.S_mo_120593.main := by
  intro N d
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (candidates N d)
    (fun b => occurrences N d b) ⟨2, OMA.P_mo_120593.mem_cand_extra le_rfl (Or.inl rfl)⟩
  refine ⟨c, hc, OMA.P_mo_120593.cand_ge hc, fun b hb => ?_⟩
  obtain ⟨c', hc', hle⟩ := OMA.P_mo_120593.key N d b hb
  exact hle.trans (hmax c' hc')
