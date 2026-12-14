import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H1_R1

open Filter Real

/-- An inverse cubic logarithmic density threshold for interval progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ A ⊆ Finset.range N, (N : ℝ) ≤ A.card * (8 * (log N) ^ 3) →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ A

/-- Some monochromatic fiber has at least the average cardinality. -/
def H2 : Prop :=
  ∀ (S U : Finset ℕ) (g : ℕ → ℕ), S.Nonempty → (∀ x ∈ S, g x ∈ U) →
    ∃ A ⊆ S, ∃ c ∈ U, (∀ x ∈ A, g x = c) ∧ S.card ≤ A.card * U.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2.H1 := by
  intro dense fiber k hk hmod
  filter_upwards [dense k hk hmod, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  intro U g hU hg
  obtain ⟨A, hA, c, _, hc, hsize⟩ := fiber (Finset.range N) U g
    ⟨0, Finset.mem_range.mpr hpos⟩ (fun x hx => hg x (by
      have := Finset.mem_range.mp hx
      omega))
  rw [Finset.card_range] at hsize
  have hreal : (N : ℝ) ≤ (A.card : ℝ) * U.card := by exact_mod_cast hsize
  obtain ⟨a, d, hd, hprog⟩ := hN A hA
    (hreal.trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  have ha : a ∈ A := by simpa using hprog 0 (by omega)
  have haN := Finset.mem_range.mp (hA ha)
  have had : a + d < N := by
    simpa using Finset.mem_range.mp (hA (hprog 1 (by omega)))
  refine ⟨a, d, hd, by omega, ?_⟩
  intro j hj
  have hx := hprog j hj
  have hxN := Finset.mem_range.mp (hA hx)
  rw [Nat.mod_eq_of_lt (show a + j * d < 2 * N by omega),
    Nat.mod_eq_of_lt (show a < 2 * N by omega)]
  exact (hc _ hx).trans (hc _ ha).symm

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H1_R1
