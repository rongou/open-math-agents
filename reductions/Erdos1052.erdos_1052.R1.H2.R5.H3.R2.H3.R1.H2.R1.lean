import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1_H2_R1

open scoped BigOperators

/-- After allowing one exceptional base, the doubling identity still forces
another linear factor in a window controlled by the number of odd bases. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ) (q : ℕ), 4 ≤ e 2 →
    (∀ t ∈ s, t ≠ 2 → 7 ≤ t) → (∀ t ∈ s, 0 < e t) →
    (∏ t ∈ s, (1 + t ^ e t)) = 2 * ∏ t ∈ s, t ^ e t →
    ∃ r ∈ s, r ≠ q ∧ e r = 1 ∧ r ≤ 8 * (s.filter (fun t => t ≠ 2)).card

/-- Two distinct linear factors in the window consume their combined
successor product in the unitary divisor sum. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    p ∈ n.primeFactors → 7 ≤ p → (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) →
    2 ≤ n.factorization p → ((p % 3 = 2 ∨ p % 5 = 4) → Even (n.factorization p)) →
    ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ r ∈ n.primeFactors, ¬ 3 ∣ 1 + r ^ n.factorization r ∧ ¬ 5 ∣ 1 + r ^ n.factorization r) →
    4 ∣ a → 4 ≤ a → 2 ^ a + 1 ∣ n → p ≤ 2 ^ a + 1 →
    q ∈ n.primeFactors → n.factorization q = 1 → p < q → q ≤ 4 * (a + 1) →
    q % 3 = 1 → q % 5 ≠ 4 → q + 1 ∣ 2 * n →
    ∀ r ∈ n.primeFactors, r ≠ q → n.factorization r = 1 → r ≤ 8 * (a + 1) →
    (q + 1) * (r + 1) ∣ 2 * n → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1.H2 := by
  intro hsecond ⟨A, hbound⟩
  refine ⟨A, ?_⟩
  intro n p q hn a hp hp7 hmin hrep hpar h3 h5 hfree hfour ha hseed hple
    hq he hlt hsize hres3 hres5 hd
  have hval := Nat.factorization_def n Nat.prime_two
  change 4 ≤ padicValNat 2 n at ha
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  obtain ⟨r, hr, hrq, her, hsz⟩ := hsecond n.primeFactors (fun t => n.factorization t) q
    (by omega) (fun t ht ht2 => hp7.trans (hmin t ht ht2))
    (fun t ht => (Nat.prime_of_mem_primeFactors ht).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors ht))
    (by simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'] using hprod)
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  apply hbound n p q hn hp hp7 hmin hrep hpar h3 h5 hfree hfour ha hseed hple
    hq he hlt hsize hres3 hres5 hd r hr hrq her (by omega)
  let f := fun t : ℕ => 1 + t ^ n.factorization t
  have hmem : r ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hrq, hr⟩
  have hrem := Finset.dvd_prod_of_mem f hmem
  have hsplit := Finset.mul_prod_erase n.primeFactors f hq
  have hjoint := Nat.mul_dvd_mul_left (f q) hrem
  rw [hsplit] at hjoint
  simpa [f, he, her, hprod, Nat.add_comm] using hjoint

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1_H2_R1
