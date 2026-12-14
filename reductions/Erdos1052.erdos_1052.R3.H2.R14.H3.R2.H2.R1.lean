import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R1

/-- The odd primes supplying the largest prime through the quotient lie in a finite range. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n P r s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ ((r ^ (2 ^ s)) ^ m + 1) / (r ^ (2 ^ s) + 1) →
    r ≤ B

/-- For a fixed supplier prime, its exponents in this branch are bounded. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ E : ℕ, ∀ n P s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ ((r ^ (2 ^ s)) ^ m + 1) / (r ^ (2 ^ s) + 1) →
    n.factorization r ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2.H2 := by
  rintro ⟨B, hB⟩ hE
  choose E hE using hE
  let D := (Finset.range (B + 1)).sup E
  refine ⟨(B + 1) ^ D + 2, ?_⟩
  intro n P r s m hn hP hmax hr hr2 hm1 hm he hb hq
  have hrB := hB n P r s m hn hP hmax hr hr2 hm1 hm he hb hq
  have heD : n.factorization r ≤ D :=
    (hE r n P s m hn hP hmax hr hr2 hm1 hm he hb hq).trans
      (Finset.le_sup (f := E) (Finset.mem_range.mpr (by omega)))
  have hd := dvd_trans hq (Nat.div_dvd_of_dvd
    (show r ^ (2 ^ s) + 1 ∣ (r ^ (2 ^ s)) ^ m + 1 by
      simpa using hm.nat_add_dvd_pow_add_pow (x := r ^ (2 ^ s)) (y := 1)))
  rw [← pow_mul, ← he] at hd
  have hPle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hpow : r ^ n.factorization r ≤ (B + 1) ^ D :=
    (Nat.pow_le_pow_left (by omega : r ≤ B + 1) _).trans
      (Nat.pow_le_pow_right (by omega) heD)
  have hsub : n.primeFactors ⊆ Finset.range ((B + 1) ^ D + 2) := by
    intro q hq'
    have := hmax q hq'
    exact Finset.mem_range.mpr (by omega)
  simpa using Finset.card_le_card hsub

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R1
