import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1

/-- For a fixed supplier, the first exponent giving minus one modulo the
largest prime is bounded uniformly in the quotient branch. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ n P s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ ((r ^ (2 ^ s)) ^ m + 1) / (r ^ (2 ^ s) + 1) →
    ∃ k ≤ K, P ∣ r ^ k + 1

/-- A bounded prime support allows only finitely many unitary perfect numbers. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q ∈ n.primeFactors, q ≤ B) → n ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2.H2 := by
  intro hperiod hfinite r
  obtain ⟨K, hK⟩ := hperiod r
  obtain ⟨S, hS⟩ := hfinite (r ^ K + 1)
  refine ⟨S.sup (fun n => n.factorization r), ?_⟩
  intro n P s m hn hP hmax hr hr2 hm1 hm he hb hq
  obtain ⟨k, hk, hd⟩ := hK n P s m hn hP hmax hr hr2 hm1 hm he hb hq
  have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos hk
  have hbound := Nat.le_of_dvd (Nat.succ_pos _) hd
  apply Finset.le_sup (f := fun n : ℕ => n.factorization r)
  apply hS n hn
  intro q hmem
  exact (hmax q hmem).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1
