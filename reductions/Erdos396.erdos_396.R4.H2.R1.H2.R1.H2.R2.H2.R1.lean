import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1

/-- A uniform lower bound for the upper density of starts surviving the
carry-free cofactor sieve and the finitely many remaining prime tests up to B. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∃ D : ℕ, 0 < D ∧
    ∀ B M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N < D * S.card ∧
      ∀ a ∈ S, ∀ p q : ℕ, p.Prime → k < p →
        p ^ (q.centralBinom.factorization p + 1) * q ∈
          Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2)) →
        B < p ∧ 0 < q.centralBinom.factorization p

/-- For fixed width, the upper density of windows meeting a positive
multiple of a prime square above the cutoff tends to zero. -/
def H2 : Prop :=
  ∀ W D : ℕ, ∃ B M : ℕ, ∀ N ≥ M, ∃ T : Finset ℕ, D * T.card ≤ N ∧
    ∀ a < N, ∀ m ∈ Set.Ioc a (a + W), ∀ p : ℕ, p.Prime → B < p →
      p ^ 2 ∣ m → a ∈ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2.H2 := by
  intro lower tail L
  obtain ⟨k, hk, D, _, hl⟩ := lower L
  let W := k + (k + 2).factorial ^ (2 * k + 2)
  obtain ⟨B, M, ht⟩ := tail W D
  obtain ⟨N, hN, S, hS, hs, sieve⟩ := hl B M
  obtain ⟨T, hT, cover⟩ := ht N hN
  have hsub : ¬ S ⊆ T := by
    intro h
    exact (Nat.not_lt_of_ge hT) (hs.trans_le (Nat.mul_le_mul_left D (Finset.card_le_card h)))
  obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp hsub
  refine ⟨k, hk, a, ?_⟩
  intro p q hp hkp hm
  obtain ⟨hB, he⟩ := sieve a ha p q hp hkp hm
  apply hat
  apply cover a (Finset.mem_range.mp (hS ha)) _ (by simpa [W, Nat.add_assoc] using hm) p hp hB
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : 2 ≤ q.centralBinom.factorization p + 1)) _

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1
