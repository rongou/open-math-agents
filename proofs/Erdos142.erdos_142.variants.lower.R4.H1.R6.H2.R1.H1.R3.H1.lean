import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3
open Finset

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3.H1
  intro k N S hk hS hAP
  classical
  set M := N + k - 1 with hM
  let F : ℕ → Finset ℕ := fun b => S.filter (fun x => b ≤ x + k - 1 ∧ x + k - 1 < b + k)
  have hwin : ∀ b, (F b).card ≤ k - 1 := by
    intro b
    by_contra hc
    push_neg at hc
    have hsub : F b ⊆ Icc (b + 1 - k) b := by
      intro x hx
      simp only [F, mem_filter] at hx
      have := mem_Icc.mp (hS hx.1)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hcardI : (Icc (b + 1 - k) b).card = b + 1 - (b + 1 - k) := Nat.card_Icc _ _
    have hle := card_le_card hsub
    have heq : F b = Icc (b + 1 - k) b :=
      eq_of_subset_of_card_le hsub (by omega)
    apply hAP
    refine ⟨b + 1 - k, 1, one_pos, fun i hi => ?_⟩
    have hmem : b + 1 - k + i * 1 ∈ F b := by
      rw [heq]; exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact (mem_filter.mp hmem).1
  have hdc : ∑ b ∈ Icc 1 M, (F b).card = k * S.card := by
    have h1 : ∑ b ∈ Icc 1 M, (F b).card = ∑ x ∈ S,
        ((Icc 1 M).filter (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)).card := by
      simp only [F, card_filter]
      first | exact sum_comm | rw [sum_comm]
    rw [h1]
    have h2 : ∀ x ∈ S, ((Icc 1 M).filter
        (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)).card = k := by
      intro x hx
      have hx' := mem_Icc.mp (hS hx)
      have he : (Icc 1 M).filter (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)
          = Icc x (x + k - 1) := by
        ext b; simp only [mem_filter, mem_Icc]; omega
      rw [he, Nat.card_Icc]; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  calc k * S.card = ∑ b ∈ Icc 1 M, (F b).card := hdc.symm
    _ ≤ ∑ b ∈ Icc 1 M, (k - 1) := sum_le_sum (fun b _ => hwin b)
    _ = (k - 1) * M := by
      rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, mul_comm]

end ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H1.leaf
