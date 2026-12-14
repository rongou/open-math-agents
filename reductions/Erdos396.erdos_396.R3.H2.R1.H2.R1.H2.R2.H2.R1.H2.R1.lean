import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Combining a joint smoothness count with relative digit retention. -/
-- Source: reductions/Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R1.lean

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Joint smoothness for arbitrarily large windows with a cutoff-independent density. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∀ T0 : ℕ, ∃ T : ℕ, T0 ≤ T ∧
    T ≤ D * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card

def H2 : Prop :=
  ∀ k : ℕ, ∃ E : ℕ, 0 < E ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∃ T1 : ℕ, ∀ T : ℕ, T1 ≤ T →
    ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card ≤
    E * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        ∃ r : ℕ, p ≤ 2 * ((((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p)))).card

def H3 : Prop :=
  ∀ D k B M : ℕ, 0 < D → 2 * D * (k + 1) ≤ B →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro smooth retain loss k
  obtain ⟨D, hd, hs⟩ := smooth k
  obtain ⟨E, he, hr⟩ := retain k
  let B := max (2 * k + 2) (2 * (D * E) * (k + 1))
  have hb : 2 * k + 2 ≤ B := le_max_left _ _
  have hb' : 2 * (D * E) * (k + 1) ≤ B := le_max_right _ _
  obtain ⟨u, hu⟩ := hr B hb
  obtain ⟨v, hv⟩ := loss (D * E) k B (B.factorial ^ (k + 1)) (Nat.mul_pos hd he) hb'
  obtain ⟨T, ht, hc⟩ := hs B hb (max u v)
  have bound := hc.trans (Nat.mul_le_mul_left D (hu T ((le_max_left u v).trans ht)))
  rw [← Nat.mul_assoc] at bound
  refine ⟨k, le_rfl, B, T, hb, ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (hv T ((le_max_right u v).trans ht)) bound)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
