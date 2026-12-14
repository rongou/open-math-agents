import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1

-- Expand the unitary divisor sum over the odd prime support.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≤ 1) →
    0 < padicValNat 2 n →
    let m := padicValNat 2 n
    let S := n.primeFactors.erase 2
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p)

-- For 7, 8 and 9, propagating forced factors produces a repeated odd prime.
def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 7 ≤ m → m < 10 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ≠ 2 ^ (m + 1) * (∏ p ∈ S, p)

-- Graham's chain bounds first eliminate the odd and 0 mod 4 cases,
-- then force 7, 13 and 103 in the remaining case.
def H3 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) →
    m % 4 = 2 ∧ 7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S

-- The final chain estimate eliminates the branch containing 103.
def H4 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m → m % 4 = 2 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) → 7 ∈ S → 13 ∈ S → 103 ∈ S →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ≠ 2 ^ (m + 1) * (∏ p ∈ S, p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2.H1 := by
  intro expand small force exclude n hn hsq
  by_contra! h
  let m := padicValNat 2 n
  let S := n.primeFactors.erase 2
  have hm : 7 ≤ m := h
  have hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  have he := expand n hn hsq (by omega)
  by_cases hl : m < 10
  · exact small m S hm hl hs he
  · obtain ⟨hr, h7, h13, h103⟩ := force m S (by omega) hs he
    exact exclude m S (by omega) hr hs h7 h13 h103 he

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1
