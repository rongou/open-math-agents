import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2

open Filter Real

-- A horizontal arm of length k-1 and one point immediately below its base.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∀ᶠ N : ℕ in atTop, ∀ G : Finset (ℕ × ℕ),
      G ⊆ (Finset.Icc 1 (k * N)).product (Finset.Icc 1 N) →
      (N : ℝ) ^ 2 < 2 * G.card * log (N : ℝ) ^ 4 →
      ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ G ∧
        ∀ i < k - 1, (x + i * d, y + d) ∈ G

-- Shearing B times the vertical interval by (k-1)y preserves cardinality.
-- Projection along the shear sends the lower point to the last AP term.
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
    (B : Set ℕ).IsAPOfLengthFree k →
    ∃ G : Finset (ℕ × ℕ),
      G ⊆ (Finset.Icc 1 (k * N)).product (Finset.Icc 1 N) ∧
      G.card = N * B.card ∧
      ∀ x y d : ℕ, 0 < d → (x, y) ∈ G →
        ¬ ∀ i < k - 1, (x + i * d, y + d) ∈ G

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H2 := by
  intro corners shear k hk hmod
  filter_upwards [corners k hk hmod, eventually_gt_atTop (0 : ℕ)] with N hcorn hN
  intro s B hB _ hfree
  obtain ⟨G, hbox, hcard, havoid⟩ := shear k N hk B hB hfree
  by_contra! hlarge
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hgrid : (N : ℝ) ^ 2 < 2 * G.card * log (N : ℝ) ^ 4 := by
    rw [hcard, Nat.cast_mul]
    nlinarith only [mul_lt_mul_of_pos_left hlarge hpos]
  obtain ⟨x, y, d, hd, hbase, harm⟩ := hcorn G hbox hgrid
  exact havoid x y d hd hbase harm

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2
