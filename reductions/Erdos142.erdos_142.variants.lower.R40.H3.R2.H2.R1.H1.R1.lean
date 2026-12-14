import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1

open Filter

/-- The five-term quasipolynomial threshold at dyadic density.
At density above two to the minus m, the logarithm of the required
interval length is at most polynomial in m. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ m N : ℕ, 2 ≤ m → 2 ^ (m ^ C) ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N < 2 ^ m * S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S

/-- Choose a dyadic density scale for a cubic loss while keeping any
fixed power of the scale within the available logarithmic length. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ j : ℕ in atTop, ∃ m : ℕ,
    2 ≤ m ∧ m ^ C ≤ j ∧ j ^ 3 ≤ 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1.H1 := by
  rintro ⟨C, hprog⟩ hscale
  filter_upwards [hscale C] with j hj
  obtain ⟨m, hm, hlength, hbudget⟩ := hj
  intro S hS hfree
  by_contra! hdense
  apply hfree
  refine hprog m (4 ^ j) hm ?_ S hS ?_
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlength).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
  · exact hdense.trans_le (Nat.mul_le_mul_right _ hbudget)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1
