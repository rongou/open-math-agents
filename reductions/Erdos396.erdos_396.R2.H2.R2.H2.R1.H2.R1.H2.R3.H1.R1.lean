import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3
import Mathlib

/-! Transfer a uniform bound on prime factors of the whole product to each term of the window. -/
-- Source: reductions/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R3.lean

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1

open Finset
open scoped Classical

/-- Positive density in the upper half with a common cutoff for the entire product. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D B₀ : ℕ, 0 < D ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
      T ≤ D * ((range T).filter fun t => T ≤ 2 * t ∧
        ∀ p : ℕ, p.Prime → B < p →
          p ∣ (∏ i ∈ range (k + 1), (M * (t + 1) - 1 - i)) → p ^ 2 ≤ M * T).card

/-- The common cutoff controls twice every shifted term in the upper half. -/
def H2 : Prop :=
  ∀ k M T t i : ℕ, k + 1 < M → T ≤ 2 * t → i ≤ k →
    M * T ≤ 2 * (M * (t + 1) - 1 - i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3.H1 := by
  intro dense cutoff
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3.H1
  intro k
  obtain ⟨D, B₀, hD, hB⟩ := dense k
  refine ⟨D, B₀, hD, ?_⟩
  intro B hb hk M hm hprime T₀
  obtain ⟨T, ht, hc⟩ := hB B hb hk M hm hprime T₀
  refine ⟨T, ht, hc.trans (Nat.mul_le_mul_left D (card_le_card ?_))⟩
  intro t h
  obtain ⟨hmem, hhalf, hprod⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hmem, ?_⟩
  intro i hi p hp hbp hd
  have hfactor : M * (t + 1) - 1 - i ∣
      ∏ j ∈ range (k + 1), (M * (t + 1) - 1 - j) :=
    dvd_prod_of_mem (fun j => M * (t + 1) - 1 - j) (mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (hprod p hp hbp (hd.trans hfactor)).trans (cutoff k M T t i hm hhalf hi)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1
