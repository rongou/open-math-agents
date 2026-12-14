import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1

/-! A progression count above the density threshold forces a positive difference. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1

open Real

/-- Quantitative supersaturation, counting ordered starts and nonnegative differences. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N →
      D * (N + 1 : ℝ) < A.card * log ((N : ℝ) + 2) ^ (1 + δ) →
      (N + 1) * (Nat.sqrt N + 1) ≤
        (((Finset.range N).product (Finset.range N)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card

/-- In a progression-free set every counted pair has zero difference,
and its starting point belongs to the set. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
    (((Finset.range N).product (Finset.range N)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card ≤ A.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1.H1 := by
  intro hs hf k hk hm
  obtain ⟨δ, D, hδ, hD, h⟩ := hs k hk hm
  refine ⟨δ, D, hδ, hD, ?_⟩
  intro N A hA hfree
  have hlog : 0 < log ((N : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).2
  by_contra! hbad
  have hcount := (h N A hA hbad).trans (hf k N hk A hfree)
  have hsize : A.card ≤ N := (Finset.card_le_card hA).trans_eq (Finset.card_range N)
  have hlow : N + 1 ≤ (N + 1) * (Nat.sqrt N + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1
