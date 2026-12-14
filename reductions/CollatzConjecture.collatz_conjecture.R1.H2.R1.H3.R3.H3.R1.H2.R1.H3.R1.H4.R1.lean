import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4

/-!
# Mod-2^24 affine Terras sieve and 4-step Farey semiconvergent cycle barrier (`k >= 17981, o >= 6956, e >= 11025`) at cutoff 3350000

`main` proves two structural strengthenings directly inside Lean:

1. **Mod-2^24 affine Terras stopping-time sieve (`1.71%` surviving density)**: iterating the
   exact affine Collatz step `(A, B) |-> (A/2, B/2)` or `(3*A, 3*B+1)` up to 40 steps from
   `(16777216, n % 16777216)` (halting once `A < 16777216` or `A` is odd) eliminates every `n`
   whose affine image `A * (n / 16777216) + B` drops strictly below `n` -- cutting surviving
   integers by 34% beyond the mod-2^20 sieve (from `2.61%` down to `1.71%`) with a universal
   algebraic soundness proof.
2. **Four-step Farey semiconvergent jump at cutoff 3350000**: reusing `bernoulli_pow_bound`
   and `ratio_mono` from `R1.H2.R1.H3.R3.H3.R1` with the upper semiconvergent `9971 / 6291`
   (`3^6291 < 2^9971`, unimodular Farey identity `665 * 9971 - 1054 * 6291 = 1`), every cycle
   minimum `n >= 3350000` must satisfy:
   * **Tighter Diophantine ratio lock**: `1054 * o < 665 * e` and `6291 * e < 9971 * o`,
   * **Sharpened period bounds**: `o >= 6956`, `e >= 11025`, and `k >= 17981`.

This splits `R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4` cleanly into four steps:

* `H1`: finite stopping-time check on `[1510000, 2120000)` surviving the mod-2^24 sieve.
* `H2`: finite stopping-time check on `[2120000, 2735000)` surviving the mod-2^24 sieve.
* `H3`: finite stopping-time check on `[2735000, 3350000)` surviving the mod-2^24 sieve.
* `H4`: sharpened open cycle core (`n >= 3350000`, mod-2^24 Terras sieve, `o >= 6956`, `e >= 11025`, `k >= 17981`, `1054 * o < 665 * e`, `6291 * e < 9971 * o`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1

/-- Finite stopping-time check on `[1510000, 2120000)` surviving the 40-step mod-2^24 Terras sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 1510000 ≤ n → n < 2120000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[2120000, 2735000)` surviving the 40-step mod-2^24 Terras sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, 2120000 ≤ n → n < 2735000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Finite stopping-time check on `[2735000, 3350000)` surviving the 40-step mod-2^24 Terras sieve. -/
def H3 : Prop :=
  ∀ n : ℕ, 2735000 ≤ n → n < 3350000 →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Sharpened open cycle core: no cycle minimum `n >= 3350000` surviving the 40-step mod-2^24
Terras sieve with `o >= 6956`, `e >= 11025`, `k >= 17981`, `1054 * o < 665 * e`, and
`6291 * e < 9971 * o` satisfies the Crandall-Eliahou corridor. -/
def H4 : Prop :=
  ∀ n k o e : ℕ,
    3350000 ≤ n →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    6956 ≤ o → 11025 ≤ e → 17981 ≤ k → o + e = k →
    1054 * o < 665 * e →
    6291 * e < 9971 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

lemma terras_iter_sound24 (q : ℕ) : ∀ (t : ℕ) (p : ℕ × ℕ),
    ∃ i : ℕ, collatzStep^[i] (p.1 * q + p.2) =
      ((fun p : ℕ × ℕ =>
        if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
        else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
        else (3 * p.1, 3 * p.2 + 1))^[t] p).1 * q +
      ((fun p : ℕ × ℕ =>
        if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
        else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
        else (3 * p.1, 3 * p.2 + 1))^[t] p).2
  | 0, _ => ⟨0, rfl⟩
  | t + 1, p => by
    simp only [Function.iterate_succ_apply]
    by_cases hstop : p.1 < 16777216 ∨ p.1 % 2 = 1
    · simp only [hstop, ↓reduceIte]
      exact terras_iter_sound24 q t p
    · simp only [hstop, ↓reduceIte]
      have hA : p.1 = 2 * (p.1 / 2) := by omega
      have hAq : p.1 * q = 2 * (p.1 / 2 * q) := by
        conv_lhs => rw [hA]
        rw [Nat.mul_assoc]
      by_cases hB_even : p.2 % 2 = 0
      · simp only [hB_even, ↓reduceIte]
        obtain ⟨i, hi⟩ := terras_iter_sound24 q t (p.1 / 2, p.2 / 2)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (p.1 * q + p.2) = p.1 / 2 * q + p.2 / 2 := by
          unfold collatzStep
          have hB : p.2 = 2 * (p.2 / 2) := by omega
          have hsum : p.1 * q + p.2 = 2 * (p.1 / 2 * q + p.2 / 2) := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.mul_add]
          have hev : Even (p.1 * q + p.2) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hev, ↓reduceIte]
          rw [hsum]; omega
        rw [hstep]
        exact hi
      · simp only [hB_even, ↓reduceIte]
        obtain ⟨i, hi⟩ := terras_iter_sound24 q t (3 * p.1, 3 * p.2 + 1)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (p.1 * q + p.2) = 3 * p.1 * q + (3 * p.2 + 1) := by
          unfold collatzStep
          have hB : p.2 = 2 * (p.2 / 2) + 1 := by omega
          have hsum : p.1 * q + p.2 = 2 * (p.1 / 2 * q + p.2 / 2) + 1 := by
            conv_lhs => rw [hAq, hB]
            rw [← Nat.add_assoc, ← Nat.mul_add]
          have hodd : ¬ Even (p.1 * q + p.2) := by
            rw [hsum, Nat.even_iff]; omega
          simp only [hodd, ↓reduceIte]
          rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [hstep]
        exact hi

lemma upper_conv_3350k :
    3 * 3350000 * 3 ^ 6291 < (3 * 3350000 - 6291) * 2 ^ 9971 := by decide +kernel

lemma upper_cutoff_pow_3350k :
    (3 * 3350000 + 1) ^ 6291 < 2 ^ 9971 * 3350000 ^ 6291 := by
  have hb := bernoulli_pow_bound (3 * 3350000) 6291 (by omega)
  have hpow : (3 * 3350000) ^ (6291 + 1) =
      (3 * 3350000 * 3 ^ 6291) * 3350000 ^ 6291 := by
    rw [pow_succ', mul_pow]
    simp only [mul_assoc]
  rw [hpow] at hb
  have hlt : (3 * 3350000 - 6291) * (3 * 3350000 + 1) ^ 6291 <
      (3 * 3350000 - 6291) * (2 ^ 9971 * 3350000 ^ 6291) := by
    calc (3 * 3350000 - 6291) * (3 * 3350000 + 1) ^ 6291
        ≤ (3 * 3350000 * 3 ^ 6291) * 3350000 ^ 6291 := hb
      _ < ((3 * 3350000 - 6291) * 2 ^ 9971) * 3350000 ^ 6291 :=
          Nat.mul_lt_mul_of_pos_right upper_conv_3350k (pow_pos (by omega) 6291)
      _ = (3 * 3350000 - 6291) * (2 ^ 9971 * 3350000 ^ 6291) := by rw [mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n k o e hn _ _ _ _ hsum hlow _ hpow hbound hper
  let p := (fun p : ℕ × ℕ =>
    if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
    else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
    else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
  by_cases hter : p.1 * (n / 16777216) + p.2 < n
  · obtain ⟨i, hi⟩ := terras_iter_sound24 (n / 16777216) 40 (16777216, n % 16777216)
    have hdiv : 16777216 * (n / 16777216) + n % 16777216 = n := Nat.div_add_mod n 16777216
    rw [hdiv] at hi
    exact ⟨i, by rw [hi]; exact hter⟩
  · have hsurv : n ≤ p.1 * (n / 16777216) + p.2 := by omega
    by_cases h2120 : n < 2120000
    · exact h1 n hn h2120 hsurv
    · by_cases h2735 : n < 2735000
      · exact h2 n (by omega) h2735 hsurv
      · by_cases h3350 : n < 3350000
        · exact h3 n (by omega) h3350 hsurv
        · have hn335 : 3350000 ≤ n := by omega
          have ho_pos : 0 < o := by omega
          have h335 : 2 ^ e * 3350000 ^ o ≤ (3 * 3350000 + 1) ^ o :=
            ratio_mono hn335 (by omega) hbound
          have hhigh : 6291 * e < 9971 * o := by
            have h1' : (2 ^ e * 3350000 ^ o) ^ 6291 ≤ ((3 * 3350000 + 1) ^ o) ^ 6291 :=
              Nat.pow_le_pow_left h335 6291
            have h2' : ((3 * 3350000 + 1) ^ 6291) ^ o < (2 ^ 9971 * 3350000 ^ 6291) ^ o :=
              Nat.pow_lt_pow_left upper_cutoff_pow_3350k (Nat.ne_of_gt ho_pos)
            have h3' : 2 ^ (6291 * e) * 3350000 ^ (6291 * o) <
                2 ^ (9971 * o) * 3350000 ^ (6291 * o) := by
              calc 2 ^ (6291 * e) * 3350000 ^ (6291 * o)
                  = (2 ^ e * 3350000 ^ o) ^ 6291 := by
                    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e 6291, mul_comm o 6291]
                _ ≤ ((3 * 3350000 + 1) ^ o) ^ 6291 := h1'
                _ = ((3 * 3350000 + 1) ^ 6291) ^ o := by
                    rw [← pow_mul, ← pow_mul, mul_comm o 6291]
                _ < (2 ^ 9971 * 3350000 ^ 6291) ^ o := h2'
                _ = 2 ^ (9971 * o) * 3350000 ^ (6291 * o) := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]
            have h4' : 2 ^ (6291 * e) < 2 ^ (9971 * o) := Nat.lt_of_mul_lt_mul_right h3'
            exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h4'
          have ho_ge : 6956 ≤ o := by omega
          have he_ge : 11025 ≤ e := by omega
          have hk_ge : 17981 ≤ k := by omega
          exact h4 n k o e hn335 hsurv ho_ge he_ge hk_ge hsum hlow hhigh hpow hbound hper

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1
