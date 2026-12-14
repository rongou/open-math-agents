import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! A finite witness for the prime-127 child of the prime-47 reduction.
TheBarLab provided the registered recurrence. W43 and W36 supplied the search
and W114 the initial state certificates. Each displayed price is checked
against the original recurrence, with every successor in the stated family. -/

open Finset

namespace MathFleet.W406.CompactTail127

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
  (l = 44 ∧ b = 127 ∧ c = 1 ∧ D = 34359738368 ∧ X = {13,19,31,43,47,127}) ∨
  (l = 43 ∧ b = 151 ∧ c = 1 ∧ D = 274877906944 ∧ X = {13,31,43,47,127,151})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨152, 774, 13,
        (fun f => ((if f = 19 then 14 else 11) : ℚ) / 4096), (44/4096 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 1337, 13,
        (fun f => ((if f = 31 then 17 else if f = 47 then 22 else 13) : ℚ) / 8192), (87/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega

end MathFleet.W406.CompactTail127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  MathFleet.W406.CompactTail127.witness
