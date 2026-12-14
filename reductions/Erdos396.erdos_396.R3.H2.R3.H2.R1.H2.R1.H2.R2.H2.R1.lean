import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Transfer cofactor digits across a small offset. -/
-- Source: reductions/Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R2.lean
-- Source: reductions/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R3.lean

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- A window estimate for cofactor digits at every length at least five. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((((M * (t + 1) - 1) - i) / p) / p ^ r) % p))).card

/-- Arithmetic transfer: shifting out a low digit `i < p` when `p ∣ n - i`. -/
def H2 : Prop :=
  ∀ n i p r : ℕ, 0 < p → i < p → i ≤ n → p ∣ n - i →
    ((n - i) / p) / p ^ r = n / p ^ (r + 1)

section Transfer

private theorem digit_transfer (h2 : H2) {N p i : ℕ} (hp : p.Prime) (hip : i < p)
    (hdiv : p ∣ N - i)
    (h : ∃ r : ℕ, p ≤ 2 * ((((N - i) / p) / p ^ r) % p)) :
    ∃ r : ℕ, p ≤ 2 * ((N / p ^ r) % p) := by
  unfold H2 at h2
  obtain ⟨r, hr⟩ := h
  by_cases hiN : i ≤ N
  · refine ⟨r + 1, ?_⟩
    rw [← h2 N i p r hp.pos hip hiN hdiv]
    exact hr
  · exfalso
    have h0 : N - i = 0 := by omega
    rw [h0, Nat.zero_div, Nat.zero_div, Nat.zero_mod] at hr
    have := hp.two_le
    omega

end Transfer

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2
  unfold H1 at h1
  intro K
  obtain ⟨k, hKk, hk5⟩ : ∃ k, K ≤ k ∧ 5 ≤ k := ⟨max K 5, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨B, T, hB, hlt⟩ := h1 k hk5
  refine ⟨k, hKk, B, T, hB, ?_⟩
  dsimp only at hlt ⊢
  refine lt_of_lt_of_le hlt (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, fun p hp hBp i hi hdiv => ?_⟩
  exact digit_transfer h2 hp (by omega) hdiv (ht.2 p hp hBp i hi hdiv)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1
