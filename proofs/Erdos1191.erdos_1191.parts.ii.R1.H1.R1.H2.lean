import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-! The truncated union inherits its prefix bound from the preceding dyadic block. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H2
  intro B d J hloc hDens
  refine ⟨2 ^ (J + 1), fun N => ?_⟩
  let S := (Icc 1 N).filter (fun a => ∃ j, a ∈ B j)
  refine ⟨S, mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩
  · intro k hk
    obtain ⟨hkLower, hkUpper⟩ := mem_Icc.mp hk
    have hkPos : k ≠ 0 := (lt_of_lt_of_le (by positivity) hkLower).ne'
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hkLower
    let j := Nat.log 2 k - 1
    have hj : j + 1 = Nat.log 2 k := by
      dsimp [j]
      omega
    have hJ : J ≤ j := by omega
    -- The block immediately preceding the block of k lies wholly in the prefix.
    have hsub : B j ⊆ S.filter (fun x => x ≤ k) := by
      intro a ha
      obtain ⟨haLower, haUpper⟩ := mem_Ico.mp (hloc j ha)
      have hak : a ≤ k := by
        rw [hj] at haUpper
        exact haUpper.le.trans (Nat.pow_log_le_self 2 hkPos)
      have haPos : 1 ≤ a := (by positivity : 0 < 2 ^ j).trans_le haLower
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨haPos, hak.trans hkUpper⟩, ⟨j, ha⟩⟩, hak⟩
    have hkBlock : k ≤ 2 ^ j * 4 := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
      rw [← hj, pow_succ, pow_succ] at h
      omega
    have hfactor :
        (j + 1) ^ (2 * (d + 1)) * 4 ≤ (1 + Nat.log 2 k) ^ (2 * (d + 2)) := by
      rw [show 2 * (d + 2) = 2 * (d + 1) + 2 by omega, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega : 2 ≤ 1 + Nat.log 2 k) 2)
    calc
      k ≤ 2 ^ j * 4 := hkBlock
      _ ≤ ((B j).card ^ 2 * (j + 1) ^ (2 * (d + 1))) * 4 :=
        Nat.mul_le_mul_right 4 (hDens j hJ)
      _ ≤ (S.filter (fun x => x ≤ k)).card ^ 2 * (1 + Nat.log 2 k) ^ (2 * (d + 2)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card hsub) 2) hfactor
  · intro a ha
    exact (mem_filter.mp ha).2
