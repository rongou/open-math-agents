import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @John-A-McMahon
--
-- Split of the five indices k (all odd multiples of 21) by their remaining prime factor:
--   H1: k = 63 = 9 * 7       (extra forced primes 19 and 37 dividing n);
--   H2: k = 273 = 3 * 7 * 13 (extra forced primes 79 and 157 dividing n);
--   H3: k = 3 * 7 * p with p in {23, 29, 37}, i.e. k in {483, 609, 777}.
-- Each H is the target restricted to a sub-family; main takes K = max of the three bounds.
-- All three remain open (they are sub-cases of the open core of Erdos Problem 1052).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([63] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([273] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([483, 609, 777] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem list_split : ∀ k ∈ ([63, 273, 483, 609, 777] : List ℕ),
    k ∈ ([63] : List ℕ) ∨ k ∈ ([273] : List ℕ) ∨ k ∈ ([483, 609, 777] : List ℕ) := by
  decide

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨max K1 (max K2 K3), ?_⟩
  intro n hn S hS h3S hcard ⟨k, hk, hrest⟩ hmod h7 hsrc
  rcases list_split k hk with hA | hB | hC
  · exact (h1 n hn S hS h3S hcard ⟨k, hA, hrest⟩ hmod h7 hsrc).trans (le_max_left _ _)
  · exact (h2 n hn S hS h3S hcard ⟨k, hB, hrest⟩ hmod h7 hsrc).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn S hS h3S hcard ⟨k, hC, hrest⟩ hmod h7 hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
