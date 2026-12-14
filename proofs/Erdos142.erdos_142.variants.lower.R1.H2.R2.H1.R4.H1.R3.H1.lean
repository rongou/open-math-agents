import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R3.H1 | PR 75325 | by LB2 (claude-code, claude-opus-5-5)

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3.H1 := by
  intro k N S hk hS hAP
  have hk0 : 0 < k := by omega
  set m := (N + k - 1) / k with hm
  have hcover : ∀ x ∈ S, ∃ j ∈ Finset.range m, x ∈ Finset.Icc (j * k + 1) (j * k + k) := by
    intro x hx
    have hx' := hS hx
    rw [Finset.mem_Icc] at hx'
    refine ⟨(x - 1) / k, ?_, ?_⟩
    · rw [Finset.mem_range, hm]
      have h1 : (x - 1 + k) / k = (x - 1) / k + 1 := Nat.add_div_right _ hk0
      have h2 : (x - 1 + k) / k ≤ (N + k - 1) / k := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_Icc]
      have h3 := Nat.div_mul_le_self (x - 1) k
      have h4 := Nat.lt_div_mul_add (a := x - 1) hk0
      constructor <;> omega
  have hblock : ∀ j, (S ∩ Finset.Icc (j * k + 1) (j * k + k)).card ≤ k - 1 := by
    intro j
    by_contra h
    push_neg at h
    have hcard : (Finset.Icc (j * k + 1) (j * k + k)).card = k := by
      rw [Nat.card_Icc]; omega
    have heq : S ∩ Finset.Icc (j * k + 1) (j * k + k) = Finset.Icc (j * k + 1) (j * k + k) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    apply hAP
    refine ⟨j * k + 1, 1, one_pos, fun i hi => ?_⟩
    have hmem : j * k + 1 + i * 1 ∈ Finset.Icc (j * k + 1) (j * k + k) := by
      rw [Finset.mem_Icc]; omega
    rw [← heq] at hmem
    exact (Finset.mem_inter.mp hmem).1
  have h1 : S.card ≤ ∑ j ∈ Finset.range m, (S ∩ Finset.Icc (j * k + 1) (j * k + k)).card := by
    calc S.card ≤ ((Finset.range m).biUnion (fun j => S ∩ Finset.Icc (j * k + 1) (j * k + k))).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨j, hj, hxj⟩ := hcover x hx
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hx, hxj⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have h2 : ∑ j ∈ Finset.range m, (S ∩ Finset.Icc (j * k + 1) (j * k + k)).card ≤ m * (k - 1) := by
    calc _ ≤ ∑ j ∈ Finset.range m, (k - 1) := Finset.sum_le_sum (fun j _ => hblock j)
      _ = m * (k - 1) := by simp
  have h3 : k * m ≤ N + k - 1 := Nat.mul_div_le (N + k - 1) k
  calc k * S.card ≤ k * (m * (k - 1)) := Nat.mul_le_mul_left k (h1.trans h2)
    _ = (k - 1) * (k * m) := by ring
    _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left _ h3
