import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R2.H2.lean

open Erdos142 Real
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1.H2 := by
  classical
  intro s hs k _ A hA
  let B := A.erase 0
  let J := B.sup (Nat.log 2) + 1
  refine ⟨J, ?_⟩
  let w := fun n : ℕ ↦ log (n : ℝ) ^ s / (n : ℝ)
  have he : ∑ n ∈ B, w n = ∑ n ∈ A, w n := by
    by_cases hz : 0 ∈ A
    · simpa [B, w] using Finset.sum_erase_add A (fun n : ℕ ↦ log (n : ℝ) ^ s / (n : ℝ)) hz
    · simp [B, Finset.erase_eq_of_notMem hz]
  change ∑ n ∈ A, w n ≤ _
  rw [← he]
  have hm : ∀ n ∈ B, Nat.log 2 n ∈ Finset.range J := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hn))
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  apply Finset.sum_le_sum
  intro j _
  let S := B.filter (fun n ↦ Nat.log 2 n = j)
  have bounds (n : ℕ) (hn : n ∈ S) : 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
    obtain ⟨hb, hj⟩ := Finset.mem_filter.mp hn
    rw [← hj]
    exact ⟨Nat.pow_log_le_self 2 (Finset.mem_erase.mp hb).1,
      Nat.lt_pow_succ_log_self (by decide) n⟩
  have hc : S.card ≤ r k (2 ^ (j+1)) := by
    apply le_csSup
    · refine ⟨2 ^ (j+1), ?_⟩
      rintro _ ⟨U, hU, _, rfl⟩
      exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 _)
    · refine ⟨S, ?_, ?_, rfl⟩
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans (bounds n hn).1, (bounds n hn).2.le⟩
      · intro t ht hp
        apply hA t _ hp
        exact ht.trans (fun _ hn ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hn).1).2)
  let c := ((j : ℝ) + 1) ^ s / (2 : ℝ) ^ j
  have hw (n : ℕ) (hn : n ∈ S) : w n ≤ c := by
    obtain ⟨hl, hu⟩ := bounds n hn
    have hl' : (2 : ℝ)^j ≤ n := by exact_mod_cast hl
    have hu' : (n : ℝ) ≤ 2 ^ (j+1) := by exact_mod_cast hu.le
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_two_pow.trans hl)
    have hlog := Real.log_le_log (by linarith : (0 : ℝ) < n) hu'
    rw [Real.log_pow] at hlog
    have htwo : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog' : log n ≤ (j : ℝ) + 1 := by
      push_cast at hlog
      nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (j : ℝ) + 1)]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (Real.log_nonneg hn') hlog' hs.le)
      (by positivity) hl'
  calc
    ∑ n ∈ S, w n ≤ ∑ _n ∈ S, c := Finset.sum_le_sum hw
    _ = (S.card : ℝ) * c := by simp
    _ ≤ (r k (2 ^ (j+1)) : ℝ) * c := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      dsimp [c]
      positivity
    _ = _ := by dsimp [c]; ring
