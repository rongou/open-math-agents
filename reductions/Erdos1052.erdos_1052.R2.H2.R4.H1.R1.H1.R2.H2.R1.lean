import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1

-- Expand each odd prime into the factors of its successor. The odd
-- labels record all expansions, while the twos record the leaves.
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ n : ℕ, 0 < n →
      let S := (T n).primeFactors.erase 2
      n * (∏ p ∈ S, (p+1)^(T n).factorization p) =
        2^(T n).factorization 2 * (∏ p ∈ S, p^(T n).factorization p)

-- An integer-product formulation with no multiplicative function.
-- Canceling the largest odd prime successively recovers the forced
-- multiplicities, since odd prime factors of p+1 are smaller than p.
def H2 : Prop :=
  ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
    let q := (2^(2^k-1 : ℕ)+1)/3
    Nat.Prime x ∧ ∃ (e : ℕ) (S : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) ∧
      q * (∏ p ∈ S, (p+1)^m p) = 2^e * (∏ p ∈ S, p^m p) ∧
      4 * 2^e ≤ A*x ∧ m 3 ≤ B.factorization 3 ∧
      ∀ p ∈ S, p ≠ 3 → m p ≤ 1 + B.factorization p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2.H2 := by
  intro expand finiteProducts T ht hs A B
  apply ((Set.finite_singleton 0).union (finiteProducts A B)).subset
  intro k hk
  by_cases h : k = 0
  · exact Or.inl h
  right
  let q := (2^(2^k-1 : ℕ)+1)/3
  have hk1 : 1 ≤ k := by omega
  have hpow : 2^(1:ℕ) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk1
  have he : 1 ≤ 2^k-1 := by omega
  have hn := Nat.pow_le_pow_right (n := 2) (by decide) he
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨hp, hb, h3, hr⟩ := hk
  refine ⟨hp, (T q).factorization 2, (T q).primeFactors.erase 2,
    (T q).factorization, ?_, expand T ht hs q hq, hb, h3, ?_⟩
  · intro p hm
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  · intro p hm hne
    obtain ⟨hodd, hmem⟩ := Finset.mem_erase.mp hm
    exact hr p (Nat.prime_of_mem_primeFactors hmem) hodd hne

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1
