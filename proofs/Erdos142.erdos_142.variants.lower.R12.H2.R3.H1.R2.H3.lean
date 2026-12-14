import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2

/-! Bound a weighted sum on a progression-free set by counting its dyadic shells. -/

open Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2.H3 := by
  classical
  intro k A hA w b hw0 hb hw hs
  let P := A.erase 0
  let J := P.image (Nat.log 2)
  have hsum : ∑ n ∈ P, w n = ∑ n ∈ A, w n := by
    by_cases h : 0 ∈ A
    · simpa [P, hw0] using Finset.sum_erase_add A w h
    · simp [P, Finset.erase_eq_of_notMem h]
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to
    (fun n (hn : n ∈ P) ↦ show Nat.log 2 n ∈ J from Finset.mem_image_of_mem _ hn) w]
  apply le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (hs.sum_le_tsum J fun j _ ↦ mul_nonneg (hb j) (Nat.cast_nonneg _))
  let S := P.filter (fun n ↦ Nat.log 2 n = j)
  have hmem (n : ℕ) (hn : n ∈ S) :
      n ∈ A ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, ha⟩ := Finset.mem_erase.mp hp
    rw [← he]
    exact ⟨ha, Nat.pow_log_le_self _ hn0, Nat.lt_pow_succ_log_self (by decide) _⟩
  have hcard : S.card ≤ r k (2 ^ (j + 1)) := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨(Finset.Icc 1 (2 ^ (j + 1) : ℕ)).card, ?_⟩
      rintro _ ⟨U, hU, _, rfl⟩
      exact Finset.card_mono hU
    · refine ⟨S, ?_, ?_, rfl⟩
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) j)).trans (hmem n hn).2.1,
          (hmem n hn).2.2.le⟩
      · exact fun t ht ↦ hA t fun n hn ↦ (hmem n (ht hn)).1
  calc
    ∑ n ∈ S, w n ≤ ∑ _n ∈ S, b j := Finset.sum_le_sum fun n hn ↦
      hw j n (hmem n hn).2.1 (hmem n hn).2.2
    _ = b j * S.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hb j)
