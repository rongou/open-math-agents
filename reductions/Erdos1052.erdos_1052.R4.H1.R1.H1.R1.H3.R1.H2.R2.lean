import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2

/-- Bound the small primes in an occupied class, with a uniform power threshold. -/
def H1 : Prop := by
  classical
  exact ∃ C M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
      (n.primeFactors.filter fun p =>
        (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d ∧ p ^ C < 2 ^ d).card ≤ M

/-- Large primes of order d consume the product budget supplied by the d-th Mersenne number. -/
def H2 : Prop := by
  classical
  exact ∀ C d : ℕ, 0 < d → ∀ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d ≤ p ^ C) →
    S.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  rintro ⟨C, M, hsmall⟩ hlarge
  refine ⟨M + C, fun n hn ha d hd hnd => ?_⟩
  let S := n.primeFactors.filter fun p =>
    (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
      orderOf (2 : ZMod p) = d
  change S.card ≤ M + C
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by have := ha.pos; omega)
  have hs : (S.filter fun p => p ^ C < 2 ^ d).card ≤ M := by
    apply le_trans (Finset.card_le_card ?_) (hsmall n hn ha d hd hnd)
    intro p hp
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hr, h19, he, ho⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpn, hr, h19, he, ho, hlt⟩
  have hl : (S.filter fun p => ¬ p ^ C < 2 ^ d).card ≤ C := by
    apply hlarge C d hpos
    intro p hp
    obtain ⟨hp, hge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, _, _, _, ho⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn, ho, Nat.le_of_not_gt hge⟩
  have heq : _ = S.card := Finset.card_filter_add_card_filter_not (fun p : ℕ => p ^ C < 2 ^ d)
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2
