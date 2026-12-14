import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3

open Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3.H3 := by
  classical
  intro k A hA w b hw hb hbound hs
  let P := A.erase 0
  let J := P.image (Nat.log 2)
  have shell (j : ℕ) :
      ∑ n ∈ P.filter (fun n ↦ Nat.log 2 n = j), w n ≤
        b j * (r k (2 ^ (j + 1)) : ℝ) := by
    let S := P.filter (fun n ↦ Nat.log 2 n = j)
    have bounds {n : ℕ} (hn : n ∈ S) : 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.pow_log_le_self 2 (Finset.mem_erase.mp hp).1,
        Nat.lt_pow_succ_log_self (by decide) n⟩
    have hc : S.card ≤ r k (2 ^ (j + 1)) := by
      apply le_csSup
      · refine ⟨(Finset.Icc 1 (2 ^ (j + 1))).card, ?_⟩
        rintro _ ⟨T, ht, _, rfl⟩
        exact Finset.card_le_card ht
      · refine ⟨S, ?_, ?_, rfl⟩
        · intro n hn
          exact Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow.trans (bounds hn).1, (bounds hn).2.le⟩
        · intro T hT
          apply hA T
          intro n hn
          exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hT hn)).1
    calc
      _ ≤ ∑ _n ∈ S, b j := Finset.sum_le_sum fun n hn ↦
        hbound j n (bounds hn).1 (bounds hn).2
      _ = b j * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (hb j)
  calc
    _ = ∑ n ∈ P, w n := by
      by_cases h : 0 ∈ A
      · simpa [P, hw] using (Finset.sum_erase_add A w h).symm
      · simp [P, Finset.erase_eq_of_notMem h]
    _ = ∑ j ∈ J, ∑ n ∈ P.filter (fun n ↦ Nat.log 2 n = j), w n :=
      (Finset.sum_fiberwise_of_maps_to (fun n hn ↦ Finset.mem_image_of_mem (Nat.log 2) hn) w).symm
    _ ≤ _ := (Finset.sum_le_sum fun j (_ : j ∈ J) ↦ shell j).trans
      (hs.sum_le_tsum J fun j _ ↦ mul_nonneg (hb j) (Nat.cast_nonneg _))
