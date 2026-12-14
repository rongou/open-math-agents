import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R2

open Finset
open scoped Classical

-- A positive proportion of windows have at least one quotient carry at
-- every relevant prime. The proportion is uniform in the factorial cutoff.
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ B ≥ k + 2, ∀ L : ℕ, ∃ T ≥ L,
    let A := B.factorial * (k + 2).factorial ^ (k + 1)
    T ≤ C * ((range T).filter fun t =>
      let n := (t + 1) * A - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
        0 < (n / p).centralBinom.factorization p).card

-- The factorial cutoff suppresses repeated large prime factors. For
-- primes beyond the cutoff each square excludes one residue per shift.
def H2 : Prop :=
  ∀ k B : ℕ, k + 2 ≤ B → ∃ L : ℕ, ∀ T ≥ L,
    let A := B.factorial * (k + 2).factorial ^ (k + 1)
    B * ((range T).filter fun t =>
      let n := (t + 1) * A - 1
      ∃ i ≤ k, ∃ p ∈ (n - i).primeFactors, k + 1 < p ∧
        1 < (n - i).factorization p).card ≤ 2 * (k + 1) * T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2.H2 := by
  classical
  intro hc hs k
  obtain ⟨C, hC, hc⟩ := hc k
  let B := k + 2 + 2 * (k + 1) * C
  have hB : k + 2 ≤ B := by dsimp [B]; omega
  obtain ⟨L, hs⟩ := hs k B hB
  obtain ⟨T, hT, hc⟩ := hc B hB (L + 1)
  specialize hs T (by omega)
  let A := B.factorial * (k + 2).factorial ^ (k + 1)
  let n := fun t : ℕ => (t + 1) * A - 1
  let good := (range T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n t - i →
      0 < (n t / p).centralBinom.factorization p
  let bad := (range T).filter fun t =>
    ∃ i ≤ k, ∃ p ∈ (n t - i).primeFactors, k + 1 < p ∧
      1 < (n t - i).factorization p
  change T ≤ C * good.card at hc
  change B * bad.card ≤ 2 * (k + 1) * T at hs
  have hlt : bad.card < good.card := by
    by_contra! h
    have hle := Nat.mul_le_mul_left B (hc.trans (Nat.mul_le_mul_left C h))
    have hupper := Nat.mul_le_mul_left C hs
    have hstrict := Nat.mul_lt_mul_of_pos_right
      (show C * (2 * (k + 1)) < B by dsimp [B]; nlinarith) (show 0 < T by omega)
    nlinarith only [hle, hupper, hstrict]
  obtain ⟨t, ht, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨htT, hcarry⟩ := mem_filter.mp ht
  refine ⟨(t + 1) * B.factorial, Nat.mul_pos (by omega) (Nat.factorial_pos _), ?_⟩
  dsimp only
  rw [Nat.mul_assoc]
  intro p hp hpk i hi hd
  change (n t - i).factorization p ≤ (n t / p).centralBinom.factorization p + _
  have hone : (n t - i).factorization p ≤ 1 := by
    by_contra! hh
    have hn : n t - i ≠ 0 := by
      intro hz
      simp [hz] at hh
    exact hb (mem_filter.mpr ⟨htT, i, hi, p, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩, hpk, hh⟩)
  have := hcarry i hi p hp hpk hd
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R2
