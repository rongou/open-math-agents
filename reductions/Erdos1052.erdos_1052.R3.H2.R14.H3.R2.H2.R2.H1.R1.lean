import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1

/-- A large supplier and a large prime in the complementary factor cannot
occur together when the largest prime enters through the odd multiplier. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ r ^ n.factorization r + 1 →
    ∀ q ∈ (r ^ (2 ^ s) + 1).primeFactors, min r q ≤ K

/-- In the odd exponent case, a fixed smoothness cutoff for the successor
of the supplier restricts the possible suppliers to a bounded set. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < n.factorization r →
    Odd (n.factorization r) → ¬ P ∣ r + 1 → P ∣ r ^ n.factorization r + 1 →
    (∀ q ∈ (r + 1).primeFactors, q ≤ K) → r ≤ B

/-- Finiteness of square successors supported on a fixed finite set of primes.
Grouping the prime exponents modulo four reduces this to integral points
on the finitely many curves x² + 1 = a y⁴ with fourth-power-free a. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ x : ℕ, (∀ q ∈ (x ^ 2 + 1).primeFactors, q ≤ K) → x ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2.H1 := by
  rintro ⟨K, hK⟩ hOdd hSquare
  obtain ⟨A, hA⟩ := hOdd K
  obtain ⟨B, hB⟩ := hSquare K
  refine ⟨max K (max A B), ?_⟩
  intro n P r s m hn hP hmax hr hr2 hm1 hm he hb hq
  by_cases hrK : r ≤ K
  · exact hrK.trans (le_max_left _ _)
  have hd := dvd_trans hq (Nat.div_dvd_of_dvd
    (show r ^ (2 ^ s) + 1 ∣ (r ^ (2 ^ s)) ^ m + 1 by
      simpa using hm.nat_add_dvd_pow_add_pow (x := r ^ (2 ^ s)) (y := 1)))
  rw [← pow_mul, ← he] at hd
  have hsmooth : ∀ q ∈ (r ^ (2 ^ s) + 1).primeFactors, q ≤ K := by
    intro q hq'
    exact (min_le_iff.mp (hK n P r s m hn hP hmax hr hr2 hm1 hm he hb hd q hq')).resolve_left hrK
  cases s with
  | zero =>
    simp only [pow_zero, one_mul, pow_one] at he hb hsmooth
    exact (hA n P r hn hP hmax hr hr2 (he ▸ hm1) (he ▸ hm) hb hd hsmooth).trans
      ((le_max_left A B).trans (le_max_right _ _))
  | succ t =>
    rw [pow_succ, pow_mul] at hsmooth
    have hle : r ≤ r ^ (2 ^ t) := by
      calc
        r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (2 ^ t) := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos
          (by positivity : 0 < 2 ^ t)
    exact (hle.trans (hB _ hsmooth)).trans ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1
