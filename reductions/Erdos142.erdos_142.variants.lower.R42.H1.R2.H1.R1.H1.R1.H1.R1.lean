import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1

/-! Removing short-period differences from a cyclic progression estimate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1

/-- The density estimate with only the constant progressions discarded. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < A.card →
    ∃ a d : ZMod (2 * 2 ^ j), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

/-- Thin a set to representatives modulo the subgroup of small-order differences. -/
def H2 : Prop :=
  ∀ (k j : ℕ), 3 ≤ k → ∀ B : Finset (ZMod (2 * 2 ^ j)),
    ∃ A ⊆ B, B.card ≤ k * A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        Function.Injective (fun i : Fin k => i.val • (y - x))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1.H1 := by
  intro hprog hthin k hk hodd
  obtain ⟨C, hC⟩ := hprog k hk hodd
  refine ⟨k * C, fun j B hB => ?_⟩
  obtain ⟨A, hAB, hsize, hsep⟩ := hthin k j hk B
  have hs : (B.card : ℝ) ≤ (k : ℝ) * A.card := by exact_mod_cast hsize
  have hdens : C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < A.card := by
    apply lt_of_mul_lt_mul_left (a := (k : ℝ))
    · calc
        _ = (k * C) * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 := by ring
        _ < _ := hB
        _ ≤ _ := hs
    · positivity
  obtain ⟨a, d, hd, hm⟩ := hC j A hdens
  have ha : a ∈ A := by simpa using hm ⟨0, by omega⟩
  have hb : a + d ∈ A := by simpa using hm ⟨1, by omega⟩
  have hne : a ≠ a + d := by simpa using hd
  have hi := hsep a ha (a + d) hb hne
  simp only [add_sub_cancel_left] at hi
  exact ⟨a, d, fun _ _ h => hi (add_left_cancel h), fun i => hAB (hm i)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1
