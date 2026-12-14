import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1

-- Bound the starting primes of chains q, 2*q-1, ... among simple primes
-- congruent to one modulo three. Only starts have no predecessor in S.
def H1 : Prop :=
  ∀ B R : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    (((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    let S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
    ∀ p ∈ S, (p + 1) / 2 ∉ S → p ≤ M

-- A chain starting at the odd prime q has terms 1 + 2^i * (q-1).
-- At i = q-1 this is a proper multiple of q by Fermat's theorem.
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ Odd p) →
    (∀ p ∈ S, (p + 1) / 2 ∉ S → p ≤ M) → S.card ≤ K

-- Fixed-rank finiteness for the unitary divisor-sum equation.
def H3 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2.H1 := by
  intro starts chains finiteRank B R
  obtain ⟨M, hM⟩ := starts B R
  obtain ⟨K, hK⟩ := chains M
  let L := K + B + R + 2
  have hf := Set.Finite.biUnion (Set.finite_le_nat L) fun k _ => finiteRank k
  obtain ⟨A, hA⟩ := (hf.image (fun n : ℕ => n.factorization 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn h3 h5 hb hr
  let S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let T := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  let U := ((n.primeFactors.erase 2).erase 3).filter (fun p =>
    1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  have hs : S.card ≤ K := by
    apply hK S _ (hM n hn h3 h5 hb hr)
    intro p hp
    obtain ⟨hpf, hm, _⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hprime, hprime.odd_of_ne_two (by omega)⟩
  have ht : T.card ≤ B :=
    (OMA.R_Erdos1052_erdos_1052_R6_H2_R3.graham_three_adic_conservation hn h3).2.trans hb
  have sub : n.primeFactors ⊆ insert 2 (insert 3 ((S ∪ T) ∪ U)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_union]
    by_cases htwo : p = 2
    · exact Or.inl htwo
    by_cases hthree : p = 3
    · exact Or.inr (Or.inl hthree)
    apply Or.inr (Or.inr ?_)
    by_cases hT : p % 3 = 2 ∧ Odd (n.factorization p)
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, hT⟩))
    by_cases hrep : 1 < n.factorization p
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hthree, Finset.mem_erase.mpr ⟨htwo, hp⟩⟩, hrep, hT⟩)
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have he : n.factorization p = 1 := by omega
    have hnot0 : p % 3 ≠ 0 := fun h =>
      hthree ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hnot2 : p % 3 ≠ 2 := fun h => hT ⟨h, he ▸ odd_one⟩
    exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp, by omega, he⟩))
  have hcard := Finset.card_le_card sub
  have hle : n.primeFactors.card ≤ L := by
    dsimp [L]
    have hu : U.card ≤ R := hr
    have := Finset.card_insert_le 2 (insert 3 ((S ∪ T) ∪ U))
    have := Finset.card_insert_le 3 ((S ∪ T) ∪ U)
    have := Finset.card_union_le (S ∪ T) U
    have := Finset.card_union_le S T
    omega
  apply hA
  exact ⟨n, Set.mem_iUnion.mpr ⟨n.primeFactors.card, Set.mem_iUnion.mpr
    ⟨hle, ⟨hn, rfl⟩⟩⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1
