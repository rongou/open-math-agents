import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1

open Erdos142 Filter

/-- Extremal density for progression-free subsets of dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ m : ℕ in atTop,
    m ^ 2 * r k (2 ^ m) ≤ 2 ^ m

/-- Averaging the intersections with translates of an interval bounds
cyclic progression-free density by the interval extremal density. -/
def H2 : Prop :=
  ∀ k L p : ℕ, 2 ≤ k → 0 < L → L ≤ p → p.Prime →
    ∀ A : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i • d ∈ A) →
      L * A.card ≤ p * r k L

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3.H1 := by
  intro hinterval havg k hk hres
  filter_upwards [hinterval k hk hres] with m hm
  intro p hp hL A hdense
  by_contra hfree
  have h := havg k (2 ^ m) p (by omega) (by positivity) hL hp A hfree
  have hle : 2 ^ m * (m ^ 2 * A.card) ≤ 2 ^ m * p := calc
    _ = m ^ 2 * (2 ^ m * A.card) := by ring
    _ ≤ m ^ 2 * (p * r k (2 ^ m)) := Nat.mul_le_mul_left _ h
    _ = p * (m ^ 2 * r k (2 ^ m)) := by ring
    _ ≤ p * 2 ^ m := Nat.mul_le_mul_left _ hm
    _ = _ := Nat.mul_comm _ _
  exact (Nat.not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left hdense (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1
