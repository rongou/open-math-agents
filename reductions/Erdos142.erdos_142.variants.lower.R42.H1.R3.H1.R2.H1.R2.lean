import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2

open Erdos142

/-- A log-squared density bound for subsets of a cyclic group avoiding
progressions with distinct terms. The constant absorbs the doubled modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ m : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ m)),
      (¬ ∃ a d : ZMod (2 * 2 ^ m),
        Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (2 * 2 ^ m)) * d) ∧
        ∀ i : Fin k, a + (i.val : ZMod (2 * 2 ^ m)) * d ∈ A) →
      (A.card : ℝ) * (m : ℝ) ^ 2 ≤ C * (2 : ℝ) ^ m

/-- Embed an extremal interval set in the doubled cyclic group. Congruent
successive differences between representatives in one half must coincide. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∃ A : Finset (ZMod (2 * N)),
    r k N ≤ A.card ∧ ¬ ∃ a d : ZMod (2 * N),
      Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (2 * N)) * d) ∧
      ∀ i : Fin k, a + (i.val : ZMod (2 * N)) * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2.H1 := by
  intro bound embed k hk ho
  obtain ⟨C, hC⟩ := bound k hk ho
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
  apply Summable.of_nonneg_of_le (fun j ↦ by positivity) _ hs
  intro j
  obtain ⟨A, hcard, hfree⟩ := embed k (2 ^ (2 ^ j)) hk (by positivity)
  have hb := hC (2 ^ j) A hfree
  push_cast at hb
  have hr : (r k (2 ^ (2 ^ j)) : ℝ) ≤ A.card := by exact_mod_cast hcard
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = (r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans hb

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2
