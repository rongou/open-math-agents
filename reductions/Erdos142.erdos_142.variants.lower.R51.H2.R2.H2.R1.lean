import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1

open Filter Real

/-- A quantitative corners estimate for two perpendicular arms with equally
spaced marked points, each arm having m steps. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset (ℕ × ℕ),
      S ⊆ (Finset.Icc 1 (2 * N)).product (Finset.Icc 1 (2 * N)) →
      (N : ℝ) ^ 2 < S.card * log (N : ℝ) ^ 5 →
      ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m,
        (x + i * d, y) ∈ S ∧ (x, y + i * d) ∈ S

/-- Lift a progression-free set to diagonals of a square. Each difference
in the set occurs at least N times. The differences along the two arms run
in opposite directions, giving a progression of length twice the arm length
plus one. -/
def H2 : Prop :=
  ∀ N k : ℕ, 3 ≤ k → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
    (B : Set ℕ).IsAPOfLengthFree k →
    ∃ S : Finset (ℕ × ℕ),
      S ⊆ (Finset.Icc 1 (2 * N)).product (Finset.Icc 1 (2 * N)) ∧
      N * B.card ≤ S.card ∧
      ∀ x y d : ℕ, 0 < d → ¬ ∀ i ≤ k / 2,
        (x + i * d, y) ∈ S ∧ (x, y + i * d) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2.H2 := by
  intro hcorner hlift k hk _
  filter_upwards [hcorner (k / 2) (by omega), eventually_gt_atTop (0 : ℕ)]
    with N hc hN
  intro B hB _ hf
  obtain ⟨S, hs, hsize, hfree⟩ := hlift N k hk B hB hf
  by_contra! hlarge
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsize' : (N : ℝ) * B.card ≤ S.card := by exact_mod_cast hsize
  have hbig : (N : ℝ) ^ 2 < S.card * log (N : ℝ) ^ 5 := calc
    _ < (N : ℝ) * ((B.card : ℝ) * log (N : ℝ) ^ 5) := by
      simpa [pow_two] using mul_lt_mul_of_pos_left hlarge hpos
    _ = ((N : ℝ) * B.card) * log (N : ℝ) ^ 5 := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize' (by positivity)
  obtain ⟨x, y, d, hd, hi⟩ := hc S hs hbig
  exact hfree x y d hd hi

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1
