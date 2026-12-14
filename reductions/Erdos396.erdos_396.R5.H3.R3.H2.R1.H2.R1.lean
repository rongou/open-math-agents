import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

namespace OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1_H2_R1

open Finset

-- For a sufficiently small power cutoff, the combined sieve cost is
-- eventually at most one C-th of the progression length.
def H1 : Prop :=
  ∀ k C : ℕ, 0 < C → ∃ m L : ℕ, 0 < m ∧ ∀ B ≥ L, ∃ U : ℕ,
    ∀ T ≥ U, ∀ Y : ℕ, Y ^ m ≤ T → ∃ R : ℕ → ℕ,
      C * ((k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
        (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) ≤ T

-- A positive proportion survives the large-prime carry conditions,
-- uniformly in the exponent specifying the power cutoff.
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ L : ℕ, ∃ B ≥ L,
    ∀ U : ℕ, ∃ T ≥ U, ∃ Y ≥ B, Y ^ m ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T < C * G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          ∀ i ≤ k, p ∣ n - i → ∃ d : ℕ, 0 < d ∧
            p ^ d < 2 * (((n - i) / p) % p ^ d)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1.H2 := by
  intro cost density k
  obtain ⟨C, hC, hd⟩ := density k
  obtain ⟨m, L, hm, hc⟩ := cost k C hC
  obtain ⟨B, hB, ht⟩ := hd m hm (L + 2 * k + 2)
  obtain ⟨U, hu⟩ := hc B (by omega)
  obtain ⟨T, hT, Y, hY, hpow, G, hG, hcard, hcarry⟩ := ht U
  obtain ⟨R, hcost⟩ := hu T hT Y hpow
  exact ⟨B, by omega, by omega, T, Y, hY, R, G, hG,
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hcost hcard) hC.le, hcarry⟩

end OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1_H2_R1
