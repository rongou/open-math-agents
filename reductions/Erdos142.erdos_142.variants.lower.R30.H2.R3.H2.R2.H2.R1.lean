import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2

/-! Reduction to a cyclic progression count at dyadic density. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1

open Erdos142 Filter Real

/-- Dyadic supersaturation in cyclic groups, counting ordered starts and differences
including zero differences. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∃ C J : ℕ, ∀ j ≥ J, ∀ n : ℕ, [NeZero n] → ∀ S : Finset (ZMod n),
      n ≤ S.card * 2 ^ j →
      n ^ 2 ≤ ((S ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card * 2 ^ (j ^ C)

/-- Embedding the interval into a cyclic group with padding leaves only
constant progressions when the original set is progression-free. -/
def H2 : Prop :=
  ∀ k M : ℕ, 4 ≤ k → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
    (B : Set ℕ).IsAPOfLengthFree k →
    ∃ S : Finset (ZMod (4 * M + 1)), S.card = B.card ∧
      ((S ×ˢ (Finset.univ : Finset (ZMod (4 * M + 1)))).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i • p.2 ∈ S)).card ≤ M

/-- The density can be rounded down to a dyadic level while its
quasipolynomial counting loss still fits inside the interval length. -/
def H3 : Prop :=
  ∀ C J : ℕ, ∀ᶠ M : ℕ in atTop, ∃ j ≥ J,
    (4 * (M : ℝ) + 1) * exp ((log (log M)) ^ 17) ≤ M * (2 : ℝ) ^ j ∧
    2 ^ (j ^ C) ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2.H2 := by
  intro count embed calibrate k hk hmod
  obtain ⟨C, J, hcount⟩ := count k hk hmod
  filter_upwards [calibrate C J] with M hM
  obtain ⟨j, hj, hd, hloss⟩ := hM
  intro B hB hfree
  obtain ⟨S, hcard, hfew⟩ := embed k M hk B hB hfree
  apply le_of_not_gt
  intro hlarge
  have hden := (div_lt_iff₀ (exp_pos _)).mp hlarge
  have hmass : 4 * (M : ℝ) + 1 ≤ (B.card : ℝ) * 2 ^ j := by
    apply le_of_mul_le_mul_right _ (exp_pos ((log (log M)) ^ 17))
    calc
      _ ≤ _ := hd
      _ ≤ ((B.card : ℝ) * exp ((log (log M)) ^ 17)) * 2 ^ j := by
        gcongr
      _ = _ := by ring
  have hn : 4 * M + 1 ≤ S.card * 2 ^ j := by
    rw [hcard]
    exact_mod_cast hmass
  have hbound := (hcount j hj _ S hn).trans (Nat.mul_le_mul hfew hloss)
  nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1
