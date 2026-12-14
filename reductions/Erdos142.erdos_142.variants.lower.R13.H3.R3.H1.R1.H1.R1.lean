import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1

open Erdos142 Filter

/-- Distribution estimate for dyadic scales at a prescribed density threshold.
The exceptional scales need not be specified or bounded in location. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ t : ℕ in atTop,
    ∃ E : Finset ℕ, E.card ≤ t ∧
      ∀ j : ℕ, 2 ^ j < t ^ 2 * r k (2 ^ j) → j ∈ E

/-- Partitioning a dyadic interval into equal shorter intervals bounds
its normalized extremal density by that of the shorter interval. -/
def H2 : Prop :=
  ∀ k i j : ℕ, 2 ≤ k → i ≤ j →
    2 ^ i * r k (2 ^ j) ≤ 2 ^ j * r k (2 ^ i)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1.H1 := by
  intro hcount hpartition k hk hres
  filter_upwards [hcount k hk hres] with m hm
  obtain ⟨E, hcard, hE⟩ := hm
  by_contra! hlarge
  have hsub : Finset.range (m + 1) ⊆ E := by
    intro i hi
    have him : i ≤ m := by simpa using Finset.mem_range.mp hi
    apply hE
    have h := Nat.mul_le_mul_left (m ^ 2) (hpartition k i m (by omega) him)
    have hlt := Nat.mul_lt_mul_of_pos_left hlarge (by positivity : 0 < 2 ^ i)
    have hscaled : 2 ^ m * 2 ^ i < 2 ^ m * (m ^ 2 * r k (2 ^ i)) := by
      calc
        _ = 2 ^ i * 2 ^ m := Nat.mul_comm _ _
        _ < 2 ^ i * (m ^ 2 * r k (2 ^ m)) := hlt
        _ = m ^ 2 * (2 ^ i * r k (2 ^ m)) := by ring
        _ ≤ m ^ 2 * (2 ^ m * r k (2 ^ i)) := h
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left hscaled
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1_H1_R1
