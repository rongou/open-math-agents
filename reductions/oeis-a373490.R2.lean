import OMAStatements.S_oeis_a373490

-- Source: statements/oeis-a373490.lean
-- At a prime dividing a squarefree k, just one derivative term survives.
-- The coprimality this gives restricts e and the primorial sum. For odd k,
-- the derivative modulo 2 also records the parity of the number of factors.

namespace OMA.R_oeis_a373490_R2

open scoped BigOperators
open OMA.S_oeis_a373490 (ader plog)

private lemma ader_squarefree {k : ℕ} (hk : Squarefree k) :
    ader k = ∑ p ∈ k.primeFactors, k / p := by
  unfold ader
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), one_mul]

private lemma coprime_ader {k : ℕ} (hk : Squarefree k) : k.Coprime (ader k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpk hpa
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne_zero⟩
  have hmod : ader k ≡ k / p [MOD p] := by
    rw [ader_squarefree hk]
    apply Nat.sum_modEq_single (a := p)
    · intro h
      exact (h hmem).elim
    · intro q hq hqp
      apply Nat.modEq_zero_iff_dvd.mpr
      have hqk := Nat.dvd_of_mem_primeFactors hq
      have hqpCop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hp).mpr hqp
      exact (Nat.dvd_div_iff_mul_dvd hqk).mpr (hqpCop.mul_dvd_of_dvd_of_dvd hqk hpk)
  have hdiv : p ∣ k / p :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa))
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    ((Nat.dvd_div_iff_mul_dvd hpk).mp hdiv)

private lemma odd_card_constraint {k e : ℕ} (hk : Squarefree k) (hodd : Odd k)
    (heq : ader k = e * plog k) : Even k.primeFactors.card := by
  have h2k : ¬ 2 ∣ k := by
    simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hodd
  have hplog : 2 ∣ plog k := by
    unfold plog
    apply Finset.dvd_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2k (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hlt : 2 < p := lt_of_le_of_ne hprime.two_le (Ne.symm hp2)
    have hmem : 2 ∈ (Finset.range p).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_two⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hmem) _
  have hader : 2 ∣ ader k := by
    rw [heq]
    exact dvd_mul_of_dvd_right hplog e
  have hmod : ader k ≡ k.primeFactors.card [MOD 2] := by
    rw [ader_squarefree hk]
    have hsum : (∑ p ∈ k.primeFactors, k / p) ≡
        (∑ _p ∈ k.primeFactors, (1 : ℕ)) [MOD 2] := by
      apply Nat.ModEq.sum
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hquot : ¬ 2 ∣ k / p := fun hd =>
        h2k (dvd_mul_of_dvd_left hd p |>.trans (show k / p * p ∣ k by
          rw [Nat.div_mul_cancel hpd]))
      have hrem : (k / p) % 2 ≠ 0 := fun hz => hquot (Nat.dvd_iff_mod_eq_zero.mpr hz)
      change (k / p) % 2 = 1
      omega
    simpa using hsum
  exact even_iff_two_dvd.mpr
    (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hader)))

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Squarefree k → Even k →
    ∀ e : ℕ, 1 < e → Odd e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Squarefree k → Odd k → Even k.primeFactors.card →
    ∀ e : ℕ, 1 < e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373490.main := by
  intro h1 h2 k hk hs e he heq
  have hcop : k.Coprime (e * plog k) := by
    rw [← heq]
    exact coprime_ader hs
  have hke := hcop.of_dvd_right (dvd_mul_right e (plog k))
  have hkp := hcop.of_dvd_right (dvd_mul_left (plog k) e)
  by_cases hEven : Even k
  · have hOddE : Odd e := by
      apply Nat.not_even_iff_odd.mp
      intro hEvenE
      have hkd := even_iff_two_dvd.mp hEven
      have hed := even_iff_two_dvd.mp hEvenE
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hkd hed hke
    exact h1 k hk hs hEven e he hOddE hke hkp heq
  · have hOdd := Nat.not_even_iff_odd.mp hEven
    exact h2 k hk hs hOdd (odd_card_constraint hs hOdd heq) e he hke hkp heq

end OMA.R_oeis_a373490_R2
