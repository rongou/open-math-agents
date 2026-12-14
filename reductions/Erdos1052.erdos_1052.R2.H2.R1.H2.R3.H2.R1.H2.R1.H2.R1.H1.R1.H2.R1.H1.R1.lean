import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Bound both prime counts using the odd part of the shifted product over the base factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
      ordCompl[2] ((1 + d) * (∏ p ∈ c.primeFactors, (1 + p))) ≤ B

/-- Every odd prime in the squarefree product costs a factor of at least
three halves when its shifted odd part is compared with the prime. -/
def H2 : Prop :=
  ∀ A u e Q : ℕ, 0 < A → 0 < Q → Squarefree u → Odd u →
    A * (∏ p ∈ u.primeFactors, (1 + p)) = (2 ^ e * Q) * u →
    u.primeFactors.card ≤ ordCompl[2] A

/-- Among prime divisors of a power of two plus one, only three can
have a shift with odd part one. -/
def H3 : Prop :=
  ∀ a d c : ℕ, 0 < d → c ∣ 2 ^ a + 1 →
    c.primeFactors.card ≤ ordCompl[2] ((1 + d) * (∏ p ∈ c.primeFactors, (1 + p))) + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro mass cost count q k v j b hq hn hk hv hj hw hb hd hf
  obtain ⟨B, bound⟩ := mass q k v j b hq hn hk hv hj hw hb hd hf
  refine ⟨B + 1 + B, ?_⟩
  intro m hm ho hqm hcop a hka h5 hval hgt hsq d c u hp hn2 hneq hs hdc hu hcu hr hall he
  have hB := bound m hm ho hqm hcop hka h5 hval hgt hsq d c u hp hn2 hneq hs hdc hu hcu hr hall he
  have hcpos : c ≠ 0 := by
    intro hz
    simp [hdc, hz] at hgt
  have huodd : Odd u := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro ht
    have hmem : 2 ∈ (c * u).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right ht c, mul_ne_zero hcpos hu.ne_zero⟩
    exact (hall 2 hmem).1 rfl
  have hA : 0 < (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) :=
    Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ => by omega)
  have hU := cost _ u _ _ hA (pow_pos hq.pos _) hu huodd he
  have hdiv : c ∣ 2 ^ (b * m) + 1 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (2 ^ (b * m) + 1) q
    apply dvd_trans (dvd_mul_left c d)
    rw [← hdc]
    exact ⟨_, by simpa [Nat.mul_comm] using h.symm⟩
  have hC := count (b * m) d c hp.pos hdiv
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
