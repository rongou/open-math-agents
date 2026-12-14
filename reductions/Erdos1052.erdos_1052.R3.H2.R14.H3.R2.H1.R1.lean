import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1

-- Uniform control of the dyadic height of the supplier exponent.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 0 < s → Odd m →
    n.factorization r = 2 ^ s * m → P ∣ r ^ (2 ^ s) + 1 →
    s ≤ K

-- At each prescribed dyadic height, bound the possible supplier primes.
def H2 : Prop :=
  ∀ s : ℕ, ∃ K : ℕ, ∀ n P r m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 0 < s → Odd m →
    n.factorization r = 2 ^ s * m → P ∣ r ^ (2 ^ s) + 1 →
    r ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2.H1 := by
  rintro ⟨S, hS⟩ hR
  choose R hR using hR
  let B := (Finset.range (S + 1)).sup R
  let M := (B + 1) ^ (2 ^ S) + 1
  refine ⟨M + 1, ?_⟩
  intro n P r s m hn hP hmax hr hr2 hs hm he hd
  have hsS := hS n P r s m hn hP hmax hr hr2 hs hm he hd
  have hrR := hR s n P r m hn hP hmax hr hr2 hs hm he hd
  have hrB : r ≤ B := hrR.trans (Finset.le_sup (f := R) (Finset.mem_range.mpr (by omega)))
  have hPM : P ≤ M := by
    apply (Nat.le_of_dvd (Nat.succ_pos _) hd).trans
    apply Nat.succ_le_succ
    exact (Nat.pow_le_pow_left (by omega : r ≤ B + 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos B) (Nat.pow_le_pow_right (by decide) hsS))
  have hsub : n.primeFactors ⊆ Finset.range (M + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hmax q hq).trans hPM))
  simpa using Finset.card_le_card hsub

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H1_R1
