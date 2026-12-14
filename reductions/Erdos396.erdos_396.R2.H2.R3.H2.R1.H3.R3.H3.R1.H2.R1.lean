import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1
import Mathlib

/-! Remove the exceptional set by counting windows with a high quotient digit. -/
-- Source: reductions/Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3.R1.lean

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1

open Finset
open scoped Classical

/-- Count indices where all relevant quotients have a large digit. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → (M * (t + 1) - 1) % p ≤ k →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p) / p ^ r) % p))).card

/-- Transfer one high digit back to a lower bound on the full remainder. -/
def H2 : Prop :=
  ∀ n p r : ℕ, p.Prime → p ≤ 2 * (((n / p) / p ^ r) % p) →
    p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1.H2 := by
  classical
  intro density transfer _ _ k
  obtain ⟨B, hb, windows⟩ := density k
  refine ⟨B, hb, ?_⟩
  intro M hm smooth
  obtain ⟨T, hT⟩ := windows M hm smooth
  let good := fun t : ℕ =>
    ∀ p : ℕ, p.Prime → B < p → (M * (t + 1) - 1) % p ≤ k →
      ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p) / p ^ r) % p)
  change (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < ((range T).filter good).card at hT
  refine ⟨T, (range T).filter (fun t => ¬ good t), filter_subset .., ?_, ?_⟩
  · have partition := card_filter_add_card_filter_not (s := range T) (p := good)
    rw [card_range] at partition
    omega
  · intro t ht hn p hp hbp i hi hi'
    have hg : good t := by
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_range.mpr ht, h⟩)
    obtain ⟨r, hr⟩ := hg p hp hbp (hi'.le.trans hi)
    exact ⟨r + 2, by omega, transfer _ p r hp hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1
