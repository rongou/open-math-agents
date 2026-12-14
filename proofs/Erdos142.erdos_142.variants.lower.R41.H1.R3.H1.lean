import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3
open Finset

/-!
# Additive energy of a subset of an interval

Step H1 of reduction R41.H1.R3 of Erdős 142 (reduction by @bennybuoy): every A ⊆ [1, N] has
|A|^4 ≤ 2N · E(A, A), where E is the additive energy. The standard Cauchy–Schwarz bound.

Proof. Mathlib's `le_card_add_mul_addEnergy` gives |A|^2 |A|^2 ≤ |A + A| · E(A, A), and
A + A ⊆ [1, 2N] has at most 2N elements.
-/

open Pointwise in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3.H1 := by
  intro N A hA
  have h1 := le_card_add_mul_addEnergy A A
  have h2 : (A + A).card ≤ 2 * N := by
    calc (A + A).card ≤ (Icc 1 (2 * N)).card := card_le_card (by
          intro x hx
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
          have h3 := mem_Icc.mp (hA ha)
          have h4 := mem_Icc.mp (hA hb)
          exact mem_Icc.mpr ⟨by omega, by omega⟩)
      _ = 2 * N := by simp
  calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
    _ ≤ (A + A).card * addEnergy A A := h1
    _ ≤ 2 * N * addEnergy A A := Nat.mul_le_mul_right _ h2
