import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2_H1_R1

open Real Filter

/-- Count all ordered progressions, allowing short-period differences. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, 11 ≤ k →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 * 2 ^ j)),
      (j : ℝ) ^ (-1 - e) < (A.card : ℝ) / (2 * 2 ^ j) →
      (2 * 2 ^ j) * j <
        (Finset.univ.filter (fun p : ZMod (2 * 2 ^ j) × ZMod (2 * 2 ^ j) =>
          ∀ i : Fin k, p.1 + i.val • p.2 ∈ A)).card

/-- In the absence of a proper progression each contributing difference is
annihilated by some positive integer less than the length. -/
def H2 : Prop :=
  ∀ k j : ℕ, 11 ≤ k → ∀ A : Finset (ZMod (2 * 2 ^ j)),
    (A : Set (ZMod (2 * 2 ^ j))).IsAPOfLengthFree k →
    (Finset.univ.filter (fun p : ZMod (2 * 2 ^ j) × ZMod (2 * 2 ^ j) =>
      ∀ i : Fin k, p.1 + i.val • p.2 ∈ A)).card ≤ (2 * 2 ^ j) * k ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2.H1 := by
  rintro ⟨e, he, dense⟩ sparse
  refine ⟨e, he, ?_⟩
  intro k hk
  filter_upwards [dense k hk, eventually_ge_atTop (k ^ 2)] with j hd hj
  intro A ha
  by_contra! h
  exact (Nat.not_lt_of_ge ((sparse k j hk A ha).trans (Nat.mul_le_mul_left _ hj))) (hd A h)

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2_H1_R1
