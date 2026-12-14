import OMAReductions.R_Erdos1052_erdos_1052_R19
import Mathlib

/-! Dyadic valuations of one plus a power of an odd number and their surplus over one. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R19.H1 := by
  have valuation : ∀ p e : ℕ, Odd p →
      1 ≤ (1 + p ^ e).factorization 2 ∧
      ((1 + p ^ e).factorization 2 = 1 ↔ p % 4 = 1 ∨ Even e) ∧
      (2 ≤ (1 + p ^ e).factorization 2 ↔ p % 4 = 3 ∧ Odd e) := by
    intro p e hp
    have hp₂ := Nat.odd_iff.mp hp
    have hp₄ : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hsquare : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rcases hp₄ with h | h <;> rw [Nat.pow_mod, h]
    have hne : 1 + p ^ e ≠ 0 := by positivity
    have hpositive : 1 ≤ (1 + p ^ e).factorization 2 := by
      apply (Nat.prime_two.dvd_iff_one_le_factorization hne).mp
      rw [add_comm, ← even_iff_two_dvd]
      exact hp.pow.add_one
    have hfour : 4 ∣ 1 + p ^ e ↔ 2 ≤ (1 + p ^ e).factorization 2 :=
      Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hne
    have hheavy : 2 ≤ (1 + p ^ e).factorization 2 ↔ p % 4 = 3 ∧ Odd e := by
      rw [← hfour, Nat.odd_iff]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
      · have hpow : p ^ (2 * k) % 4 = 1 := by
          rw [pow_mul]
          simpa [Nat.ModEq] using hsquare.pow k
        omega
      · have hpow : p ^ (2 * k + 1) % 4 = p % 4 := by
          rw [pow_succ, pow_mul]
          simpa only [Nat.ModEq, one_pow, one_mul] using (hsquare.pow k).mul_right p
        omega
    refine ⟨hpositive, ?_, hheavy⟩
    have hresidue : (¬ p % 4 = 3) ↔ p % 4 = 1 := by omega
    rw [← hresidue, ← Nat.not_odd_iff_even, ← not_and_or, ← hheavy]
    omega
  refine ⟨fun p e hp hp₂ _ => (valuation p e (hp.odd_of_ne_two hp₂)).2, ?_⟩
  intro n _ hbalance S Q
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  change padicValNat 2 n + 1 = ∑ p ∈ S, v p at hbalance
  change padicValNat 2 n + 1 = S.card + ∑ p ∈ Q, (v p - 1) ∧
    S.card + Q.card ≤ padicValNat 2 n + 1 ∧
    (Q = ∅ ↔ S.card = padicValNat 2 n + 1)
  have hpoint : ∀ p ∈ S, 1 ≤ v p ∧ (2 ≤ v p ↔ p ∈ Q) := by
    intro p hp
    obtain ⟨hp₂, hpFactors⟩ := Finset.mem_erase.mp hp
    have hpOdd := (Nat.prime_of_mem_primeFactors hpFactors).odd_of_ne_two hp₂
    obtain ⟨hpos, _, hheavy⟩ := valuation p (n.factorization p) hpOdd
    exact ⟨hpos, by simpa [Q, hp] using hheavy⟩
  have hsub : Q ⊆ S := Finset.filter_subset _ _
  have hsurplus : (∑ p ∈ Q, (v p - 1)) = ∑ p ∈ S, (v p - 1) := by
    apply Finset.sum_subset hsub
    intro p hp hpQ
    have hpos := (hpoint p hp).1
    have hnheavy : ¬ 2 ≤ v p := fun h => hpQ ((hpoint p hp).2.mp h)
    omega
  have hsum : padicValNat 2 n + 1 = S.card + ∑ p ∈ Q, (v p - 1) := by
    rw [hbalance, hsurplus, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpos := (hpoint p hp).1
    omega
  have hcard : Q.card ≤ ∑ p ∈ Q, (v p - 1) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    have hheavy := (hpoint p (hsub hp)).2.mpr hp
    omega
  refine ⟨hsum, by omega, ?_⟩
  constructor
  · intro hempty
    simpa [hempty] using hsum.symm
  · intro hsat
    exact Finset.card_eq_zero.mp (by omega)
