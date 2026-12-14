import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
import Mathlib

-- Step wp-uniqueness-conjecture-for-markov-numbers.R1.H3.R1.H1: Zhang's `3c + 2` case.

/-!
# Markov uniqueness when `c` is odd and `3c + 2` is a prime power

For a normalized Markov triple `(a, b, c)` we have `(a + b)^2 + c^2 = a b (3c + 2)`. If
`3c + 2 = q^k` with `c` odd, then `q` is odd and does not divide `c`, so the sums `s = a + b` and
`s' = a' + b'` of two triples with the same `c` satisfy `q^k ∣ s - s'` or `q^k ∣ s + s'`. Since
`2 (a + b) < 3c + 2`, both `|s - s'|` and `s + s'` are below `q^k`, so `s = s'` (the second case
is impossible as `s + s' > 0`). Then `ab = a'b'`, and the triples agree.
(Y. Zhang, Acta Arith. 128 (2007), 295-301.) Uses the lemmas of the reduction file.
-/

namespace OMA.P_markov_R1_H3_R1_H1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1

theorem two_sum_lt {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) : 2 * (a + b) < 3 * c + 2 := by
  by_contra hcon
  push_neg at hcon
  have h1 : 3 * c + 2 ≤ 2 * a + 2 * b := by omega
  have hA : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by exact_mod_cast heq
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℤ) ≤ c := by exact_mod_cast hbc
  have h1' : 3 * (c : ℤ) + 2 ≤ 2 * a + 2 * b := by exact_mod_cast h1
  rcases eq_or_lt_of_le ha' with h | h
  · rw [← h] at hA h1' hab'
    nlinarith
  · have h2 : (2 : ℤ) ≤ a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hbc' (by nlinarith : (0:ℤ) ≤ a * b)]

theorem solution_aux : H1 := by
  intro a b c a' b' ht ht' hodd hpp
  obtain ⟨ha, hab, hbc, heq⟩ := ht
  obtain ⟨ha', hab', hbc', heq'⟩ := ht'
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).mp hpp
  have hN : (q : ℤ) ^ k = 3 * (c : ℤ) + 2 := by exact_mod_cast hqk
  obtain ⟨hq2, hqc⟩ := prime_facts hq hk hodd _ hN (Or.inr rfl)
  have e1 := markov_add_identity heq
  have e2 := markov_add_identity heq'
  have hx : (q : ℤ) ^ k ∣ ((a : ℤ) + b) ^ 2 + (c : ℤ) ^ 2 := by
    rw [e1, hN]; exact dvd_mul_left _ _
  have hy : (q : ℤ) ^ k ∣ ((a' : ℤ) + b') ^ 2 + (c : ℤ) ^ 2 := by
    rw [e2, hN]; exact dvd_mul_left _ _
  have s1 : (2 : ℤ) * (a + b) < 3 * c + 2 := by exact_mod_cast two_sum_lt ha hab hbc heq
  have s2 : (2 : ℤ) * (a' + b') < 3 * c + 2 := by exact_mod_cast two_sum_lt ha' hab' hbc' heq'
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have ha1' : (1 : ℤ) ≤ a' := by exact_mod_cast ha'
  have hab1 : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hab1' : (a' : ℤ) ≤ b' := by exact_mod_cast hab'
  have hss : (a : ℤ) + b = (a' : ℤ) + b' := by
    rcases prime_pow_dvd_sub_or_add hq hq2 hk hx hy hqc with h | h
    · have h0 : ((a : ℤ) + b) - ((a' : ℤ) + b') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
    · have h0 : ((a : ℤ) + b) + ((a' : ℤ) + b') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
  have hmul : (a : ℤ) * b = (a' : ℤ) * b' := by
    have hNpos : (0 : ℤ) < 3 * (c : ℤ) + 2 := by positivity
    have : (a : ℤ) * b * (3 * c + 2) = (a' : ℤ) * b' * (3 * c + 2) := by
      rw [← e1, ← e2, hss]
    exact mul_right_cancel₀ hNpos.ne' this
  have hfac : ((a : ℤ) - a') * ((a : ℤ) - b') = 0 := by
    have hb : (b : ℤ) = a' + b' - a := by linarith
    rw [hb] at hmul
    linear_combination -hmul
  rcases mul_eq_zero.mp hfac with h | h
  · have h1 : (a : ℤ) = a' := by linarith
    have h2 : (b : ℤ) = b' := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have h1 : (a : ℤ) = b' := by linarith
    have h2 : (b : ℤ) = a' := by linarith
    have h3 : (a : ℤ) = a' := by linarith
    have h4 : (b : ℤ) = b' := by linarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

end OMA.P_markov_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.H1 :=
  OMA.P_markov_R1_H3_R1_H1.solution_aux
