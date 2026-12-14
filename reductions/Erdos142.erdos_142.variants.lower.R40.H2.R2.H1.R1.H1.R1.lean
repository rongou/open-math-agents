import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1

open Filter Erdos142

/-- Embed an extremal interval set in a cyclic group with room to lift
the two consecutive midpoint equations back to the integers. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∃ A : Finset (ZMod (4 * N)), A.card = r 4 N ∧
    ¬ ∃ a d : ZMod (4 * N), d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + i • d ∈ A

/-- At dyadic moduli, inverse cubic logarithmic density forces a progression. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (ZMod (4 * 2 ^ n)),
    4 * 2 ^ n ≤ n ^ 3 * A.card →
    ∃ a d : ZMod (4 * 2 ^ n), d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + i • d ∈ A

set_option maxRecDepth 32768 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H1 := by
  intro he hc
  unfold H2 at hc
  obtain ⟨b, hb⟩ := eventually_atTop.1 hc
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H1
  apply eventually_atTop.2
  refine ⟨8 * (b + 8192), ?_⟩
  intro j hj
  let n := j / 8
  have hn : 8192 ≤ n := by apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2; omega
  have hbn : b ≤ n := by apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2; omega
  obtain ⟨A, hcard, hfree⟩ := he (2 ^ n) (by positivity)
  have hbound : n ^ 3 * A.card < 4 * 2 ^ n := by
    by_contra! h
    exact hfree (hb n hbn A h)
  have hjn : j + 1 ≤ 16 * n := by have h := Nat.mod_add_div j 8; have hm := Nat.mod_lt j (by decide : 0 < 8); change j + 1 ≤ 16 * (j / 8); omega
  have hsq := Nat.pow_le_pow_left hjn 2
  have hcube := Nat.mul_le_mul_right (n ^ 2) hn
  have hcoef : 4 * (2 * (4 * (j + 1) ^ 2)) ≤ n ^ 3 := by
    nlinarith only [hsq, hcube]
  have h := (Nat.mul_le_mul_right A.card hcoef).trans_lt hbound
  rw [hcard] at h
  rw [mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1
