import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

open Filter Erdos142

/-- The quantitative interval theorem at the sampling scale. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, 2 * (4 * (j + 1) ^ 2) * r 4 (2 ^ (j / 8)) < 2 ^ (j / 8)

/-- Average over translates and odd steps modulo a power of two. At least
a fraction one over twice K of the samples exceed the extremal threshold.
Each ordered first pair accounts for at most L cubed such samples. -/
def H2 : Prop :=
  ∀ (n K L : ℕ) (A : Finset ℕ), let m := 2 ^ n
    0 < n → L ≤ m → A ⊆ Finset.range m → m ≤ K * A.card →
    2 * K * r 4 L < L →
    m ^ 2 ≤ (4 * K * L ^ 3) * ((A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
      Nat.ModEq m (p.1 + c) (2 * p.2) ∧
      Nat.ModEq m (p.2 + d) (2 * c))).card

/-- The cubic multiplicity loss and density loss fit in the exponential slack. -/
def H3 : Prop :=
  ∀ᶠ j : ℕ in atTop,
    (4 * (4 * (j + 1) ^ 2) * (2 ^ (j / 8)) ^ 3) * (2 * 8 ^ j) ≤ (4 * 4 ^ j) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2.H1 := by
  intro hi hc hs
  filter_upwards [hi, hs] with j hj hsize
  intro A hsub hdense
  have hm : (2 : ℕ) ^ (2 * (j + 1)) = 4 * 4 ^ j := by
    rw [pow_mul, pow_succ]
    ring
  have h := hc (2 * (j + 1)) (4 * (j + 1) ^ 2) (2 ^ (j / 8)) A
  dsimp only at h
  rw [hm] at h
  have hL : 2 ^ (j / 8) ≤ 4 * 4 ^ j := by
    rw [← hm]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  specialize h (by omega) hL hsub (by nlinarith only [hdense]) hj
  exact Nat.le_of_mul_le_mul_left (hsize.trans h) (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1
