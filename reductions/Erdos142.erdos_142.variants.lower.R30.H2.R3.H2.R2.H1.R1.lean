import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1

open Erdos142 Filter Real
open scoped Pointwise

/-- Polynomial Balog–Szemerédi–Gowers extraction for rich midpoint triples. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (N : ℕ) (K : ℝ) (A : Finset ℕ), 2 ≤ K → A.card ≤ N →
    (N : ℝ) ^ 2 / K <
      ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card →
    ∃ S : Finset ℕ, S ⊆ A ∧ (N : ℝ) / K ^ c ≤ S.card ∧
      ((S + S).card : ℝ) ≤ K ^ c * S.card

/-- Polynomial interval modeling for a small-doubling set, with progression lifting. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ (N : ℕ) (D : ℝ) (S : Finset ℕ), 1 ≤ D → S.card ≤ N →
    (N : ℝ) / D ≤ S.card → ((S + S).card : ℝ) ≤ D * S.card →
    ∃ (M : ℕ) (B : Finset ℕ), N ≤ M ∧ B ⊆ Finset.Icc 1 M ∧
      (M : ℝ) / (2 * D) ^ d ≤ B.card ∧
      ∀ k : ℕ, 4 ≤ k → (S : Set ℕ).IsAPOfLengthFree k →
        (B : Set ℕ).IsAPOfLengthFree k

/-- The extra logarithmic power absorbs every fixed polynomial loss. -/
def H3 : Prop :=
  ∀ c d : ℕ, ∀ᶠ N : ℕ in atTop,
    2 ≤ exp ((log (log N)) ^ 16) ∧
    ∀ M : ℕ, N ≤ M →
      (M : ℝ) / exp ((log (log M)) ^ 17) <
        (M : ℝ) / (2 * exp ((log (log N)) ^ 16) ^ c) ^ d

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2.H1 := by
  rintro ⟨c, extract⟩ ⟨d, model⟩ absorb
  filter_upwards [absorb c d] with N hN
  intro A hA hrich
  obtain ⟨S, hSA, hsize, hdbl⟩ := extract N _ A hN.1 hA hrich
  have hD := one_le_pow₀ (show 1 ≤ exp ((log (log N)) ^ 16) by linarith [hN.1]) (n := c)
  obtain ⟨M, B, hM, hB, hcard, hlift⟩ :=
    model N _ S hD ((Finset.card_le_card hSA).trans hA) hsize hdbl
  refine ⟨M, B, hM.trans (by nlinarith [Nat.zero_le (M - 1), Nat.le_mul_self M]), hB,
    (hN.2 M hM).trans_le hcard, ?_⟩
  intro k hk hfree
  apply hlift k hk
  intro T hT
  exact hfree T (hT.trans hSA)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1
