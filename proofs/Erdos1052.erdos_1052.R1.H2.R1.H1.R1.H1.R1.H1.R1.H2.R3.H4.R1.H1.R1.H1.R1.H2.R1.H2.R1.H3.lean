import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! The level-45 witness for the prime-71 branch of Erdős 1052.
TheBarLab formulated the parent witness rule. W43 and W36 developed the
original search, and W114 recorded its rational certificates. Each case
below gives the original row and proves that the finite family is closed. -/

open Finset

namespace MathFleet.W406.Finite71

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  letI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 45 ∧ b = 71 ∧ c = 0 ∧ D = 134217728 ∧ X = {13,19,31,43,71}) ∨
  (l = 44 ∧ b = 103 ∧ c = 0 ∧ D = 1073741824 ∧ X = {19,31,43,71,103}) ∨
  (l = 43 ∧ b = 127 ∧ c = 0 ∧ D = 137438953472 ∧ X = {19,31,43,71,103,127}) ∨
  (l = 42 ∧ b = 151 ∧ c = 0 ∧ D = 1099511627776 ∧ X = {31,43,71,103,127,151}) ∨
  (l = 44 ∧ b = 127 ∧ c = 0 ∧ D = 17179869184 ∧ X = {13,19,31,43,71,127})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 512, 13,
        (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665) : ℚ) / 16777216),
        (65665 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 512, 13,
        (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665) : ℚ) / 16777216),
        (65665 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 608, 13,
        (fun f => ((if f = 19 then 55371 else if f = 71 then 118988 else 55280) : ℚ) / 16777216),
        (55280 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨152, 1216, 13,
        (fun f => ((if f = 31 then 33894 else if f = 71 then 118988 else if f = 103 then 40821 else 27617) : ℚ) / 16777216),
        (27617 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 1024, 13,
        (fun f => ((if f = 19 then 223697 else if f = 31 then 33894 else if f = 71 then 118988 else 32801) : ℚ) / 16777216),
        (32801 / 16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel

end MathFleet.W406.Finite71

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  MathFleet.W406.Finite71.witness
