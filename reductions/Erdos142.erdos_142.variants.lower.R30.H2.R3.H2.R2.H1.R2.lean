import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2

open Erdos142 Filter Real
open scoped Pointwise

/-- Polynomial Balog–Szemerédi–Gowers extraction for a rich midpoint graph,
with fourfold sumset growth controlled by Plünnecke's inequality. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (K : ℝ), 2 ≤ K → A.card ≤ N →
    (N : ℝ)^2 / K < ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2*p.2-p.1 ∈ A)).card →
    ∃ S ⊆ A, (N : ℝ) / K^c ≤ S.card ∧
      ((S + S + S + S).card : ℝ) ≤ N * K^c

/-- Ruzsa modeling at a prescribed minimum modulus, restricted to an
interval so that progressions lift through the Freiman isomorphism. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S A : Finset ℕ), S ⊆ A → 0 < N →
    ∃ (M : ℕ) (B : Finset ℕ), N ≤ M ∧
      M ≤ 16 * (N + (S + S + S + S).card ^ 2 / max 1 S.card) ∧
      B ⊆ Finset.Icc 1 M ∧ S.card ≤ 16 * B.card ∧
      ∀ k : ℕ, 4 ≤ k → (A : Set ℕ).IsAPOfLengthFree k →
        (B : Set ℕ).IsAPOfLengthFree k

/-- The extra logarithmic power absorbs polynomial modeling losses. -/
def H3 : Prop :=
  ∀ c : ℕ, ∀ᶠ N : ℕ in atTop,
    let K := exp ((log (log N))^16)
    0 < N ∧ 2 ≤ K ∧ ∀ s t M b : ℕ, (N : ℝ) / K^c ≤ s →
      (t : ℝ) ≤ N * K^c → N ≤ M → M ≤ 16 * (N + t^2 / max 1 s) →
      s ≤ 16 * b → (M : ℝ) / exp ((log (log M))^17) < b

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2.H1 := by
  rintro ⟨c, extract⟩ model losses
  filter_upwards [losses c] with N hN
  obtain ⟨hpos, hK, absorb⟩ := hN
  intro A hcard hrich
  obtain ⟨S, hS, hs, ht⟩ := extract N A _ hK hcard hrich
  obtain ⟨M, B, hM, hup, hB, hb, hlift⟩ := model N S A hS hpos
  refine ⟨M, B, ?_, hB, absorb _ _ _ _ hs ht hM hup hb, hlift⟩
  exact hM.trans (Nat.le_mul_of_pos_right M (hpos.trans_le hM))

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2
