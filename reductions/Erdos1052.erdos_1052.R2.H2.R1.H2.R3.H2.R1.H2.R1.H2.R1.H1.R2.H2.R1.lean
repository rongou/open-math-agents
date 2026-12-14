import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2

/-! Separate the bound on the number of prime factors from finiteness for bounded products of shifted ratios. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    ∃ B : ℕ, ∀ m' : ℕ, 3 ≤ m' → Odd m' → (¬ q ∣ m') → Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) →
      let a := a₀ * m'
      k₀ ≤ a → 5 ≤ a → (2 ^ a + 1).factorization q = v₀ →
      1 < ordCompl[q] (2 ^ a + 1) → Squarefree (ordCompl[q] (2 ^ a + 1)) →
      ∀ d c u : ℕ, d.Prime → d ≠ 2 → d ≠ q →
        2 * q ^ j' ∣ 1 + d → ordCompl[q] (2 ^ a + 1) = d * c →
        Squarefree u → Nat.Coprime u (d * c) →
        (∀ p ∈ u.primeFactors, ∃ r ∈ (d * c).primeFactors, p < r) →
        (∀ p ∈ (c * u).primeFactors, p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) →
        (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) *
          (∏ p ∈ u.primeFactors, (1 + p)) = (2 ^ (a + 1 - k₀) * q ^ j') * u →
      c.primeFactors.card + u.primeFactors.card ≤ B

def H2 : Prop :=
  ∀ b k Q B : ℕ, 0 < b → 0 < Q →
    {m : ℕ | k ≤ b * m ∧ ∃ (d : ℕ) (S T : Finset ℕ),
      0 < d ∧ (∀ p ∈ S, 0 < p) ∧ (∀ p ∈ T, 0 < p) ∧ S.card + T.card ≤ B ∧
      ((1 + d) * (∏ p ∈ S, (1 + p)) * (∏ p ∈ T, (1 + p))) * (2 ^ (b * m) + 1) =
        (2 ^ (b * m + 1 - k) * Q) * (d * (∏ p ∈ S, p) * (∏ p ∈ T, p))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro counts finite q k v j b hq hn hk hv hj hw hb hd hf
  obtain ⟨B, bound⟩ := counts q k v j b hq hn hk hv hj hw hb hd hf
  apply (finite b k (q ^ j * q ^ v) B hb (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hq.pos _))).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, c, u, hp, hn2, hneq,
    hshift, hdc, hu, hcu, hr, hall, he⟩
  have hc := bound m hm ho hqm hcop hka h5 hval hgt hsq d c u hp hn2 hneq hshift hdc hu hcu hr hall he
  refine ⟨hka, d, c.primeFactors, u.primeFactors, hp.pos,
    fun p h => (Nat.mem_primeFactors.mp h).1.pos,
    fun p h => (Nat.mem_primeFactors.mp h).1.pos, hc, ?_⟩
  have split : q ^ (2 ^ (b * m) + 1).factorization q * ordCompl[q] (2 ^ (b * m) + 1) =
      2 ^ (b * m) + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [hdc, hval] at split
  rw [hdc] at hsq
  rw [Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (dvd_mul_left c d)),
    Nat.prod_primeFactors_of_squarefree hu, he, ← split]
  ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
