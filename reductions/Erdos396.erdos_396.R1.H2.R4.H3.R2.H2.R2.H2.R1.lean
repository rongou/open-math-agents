import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2

/-! A square-divisor cutoff bounds both the prime and the required carry count. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1

open scoped Classical

/-- Large square divisors have arbitrarily small upper density in a fixed window. -/
def H1 : Prop :=
  ∀ L K : ℕ, ∃ D B : ℕ, ∀ N ≥ B,
    K * ((Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ q : ℕ, D < q ∧ q^2 ∣ m+j).card ≤ N

/-- For a finite set of primes, almost every translate has at least the
prescribed number of carries when doubled in each of those bases. -/
def H2 : Prop :=
  ∀ L D A K : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    K * ((Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ p ≤ D ∧
        ((Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1)).filter fun s =>
          p^s ≤ (m+j) % p^s + (m+j) % p^s).card < A).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2.H2 := by
  classical
  intro htail hcarry L K
  obtain ⟨D, B, hB⟩ := htail L (2*K)
  let A := 2*(D+1)
  obtain ⟨C, hC⟩ := hcarry L D A (2*K)
  refine ⟨max B C, fun N hN => ?_⟩
  specialize hB N (by omega)
  specialize hC N (by omega)
  let S := (Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ q : ℕ, D < q ∧ q^2 ∣ m+j
  change 2*K*S.card ≤ N at hB
  let F := (Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ p ≤ D ∧
        ((Finset.Ico 1 (Nat.log p ((m+j)+(m+j)) + 1)).filter fun s =>
          p^s ≤ (m+j) % p^s + (m+j) % p^s).card < A
  change 2*K*F.card ≤ N at hC
  suffices hs : ((Finset.range N).filter fun m =>
      ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
        2 ≤ (m+j).factorization p ∧
        (m+j).centralBinom.factorization p < (m+j).factorization p) ⊆ S ∪ F by
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le S F)
    have hm := Nat.mul_le_mul_left K h
    rw [Nat.mul_add] at hm
    linarith
  intro m hm
  obtain ⟨hmN, j, hj, hjL, p, hp, _, htwo, hbad⟩ := Finset.mem_filter.mp hm
  have hdvd {k : ℕ} : p^k ∣ m+j ↔ k ≤ (m+j).factorization p := hp.pow_dvd_iff_le_factorization (by omega : m+j ≠ 0)
  apply Finset.mem_union.mpr
  by_cases hlarge : D < p
  · exact Or.inl (Finset.mem_filter.mpr ⟨hmN, j, hj, hjL, p, hlarge, hdvd.mpr htwo⟩)
  by_cases hhigh : A ≤ (m+j).factorization p
  · left
    dsimp only [S]
    refine Finset.mem_filter.mpr ⟨hmN, j, hj, hjL, p^(D+1), ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self D) (Nat.lt_two_pow_self (n := D+1)))
        (Nat.pow_le_pow_left hp.two_le (D+1))
    · rw [← pow_mul, Nat.mul_comm]
      exact hdvd.mpr hhigh
  · right
    dsimp only [F]
    refine Finset.mem_filter.mpr ⟨hmN, j, hj, hjL, p, hp, by omega, ?_⟩
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p ((m+j)+(m+j))))] at hbad
    omega

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1
