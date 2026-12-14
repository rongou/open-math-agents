import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1

/-- Multiplying the core by two large exact prime powers changes its unitary
abundancy by less than the prescribed relative error. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ k : ℕ, ∀ a b m : ℕ, k ≤ a → k ≤ b → 0 < m → Nat.Coprime m 6 →
    Erdos1052.IsUnitaryPerfect (2 ^ a * 3 ^ b * m) →
    let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
    D * (2 * m - S) < m

/-- The cores coprime to six arising from perfect numbers divisible by six
have a uniform positive relative deficit in their unitary divisor sums. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ a b m : ℕ, 0 < a → 0 < b → 0 < m → Nat.Coprime m 6 →
    Erdos1052.IsUnitaryPerfect (2 ^ a * 3 ^ b * m) →
    let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
    m ≤ D * (2 * m - S)

/-- Extract both exact prime powers while retaining the lower bounds from
divisibility by a power of six. -/
def H3 : Prop :=
  ∀ k n : ℕ, 0 < n → 6 ^ k ∣ n →
    ∃ a b m : ℕ, k ≤ a ∧ k ≤ b ∧ 0 < m ∧ Nat.Coprime m 6 ∧
      n = 2 ^ a * 3 ^ b * m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2.H2 := by
  rintro near ⟨D, gap⟩ extract
  obtain ⟨k, hk⟩ := near D
  refine ⟨k + 1, ?_⟩
  intro n hn hd
  obtain ⟨a, b, m, ha, hb, hm, hc, rfl⟩ := extract (k + 1) n hn.2 hd
  exact (not_lt_of_ge (gap a b m (by omega) (by omega) hm hc hn))
    (hk a b m (by omega) (by omega) hm hc hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
