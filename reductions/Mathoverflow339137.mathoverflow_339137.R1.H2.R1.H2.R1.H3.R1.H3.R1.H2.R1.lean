import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree 10: split off the fractional second coefficient

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `10 ≤ deg P < deg Q`, `P` not a divisible trinomial) whose product is a `0, 1`
polynomial with a zero coefficient below its degree, `P` is a `0, 1` polynomial.

`main` splits by degree. In degree 10 it shows, from `H3` alone, that `P_1` and `P_9` are `0` or `1`:

* `P_1` lies in `[0, 1]`; if it is strictly between, then either some middle coefficient
  `P_2, ..., P_9` is nonzero and `H3` applies, or `P = 1 + P_1 x + x^10` is a trinomial with
  `1 ∣ 10`, which the step excludes;
* `P_9` follows by applying the same argument to the reversed pair `(P.reverse, Q.reverse)`; there
  the trinomial case is `P = 1 + P_9 x^9 + x^10`, excluded since `10 - 9 ∣ 10`.

What is left:

* `H1`: degree 10, with `P_1, P_9 ∈ {0, 1}` given;
* `H2`: the core with `11 ≤ deg P`;
* `H3`: degree 10 with `0 < P_1 < 1` and a nonzero middle coefficient is impossible (a finite
  case analysis on the support of `P_2, ..., P_9`).
-/

open Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Mathoverflow339137

/-- Degree 10 with `P_1` and `P_9` already known to be `0` or `1`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    (P.coeff 1 = 0 ∨ P.coeff 1 = 1) → (P.coeff 9 = 0 ∨ P.coeff 9 = 1) →
    IsZeroOne P

/-- The remaining core with `11 ≤ deg P`. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    IsZeroOne P

/-- Degree 10: a fractional `P_1` together with a nonzero middle coefficient is impossible. -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) →
    0 < P.coeff 1 → P.coeff 1 < 1 → (∃ i, 2 ≤ i ∧ i ≤ 9 ∧ P.coeff i ≠ 0) → False

lemma eq_ten {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 10) (hp0 : P.coeff 0 = 1) {k : ℕ}
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hz : ∀ i, 1 ≤ i → i ≤ 9 → i ≠ k → P.coeff i = 0) :
    P = 1 + C (P.coeff k) * X ^ k + X ^ 10 := by
  have hp10 : P.coeff 10 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge 10 n with hn | hn
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · by_cases h0 : n = 0
    · subst h0
      rw [hp0, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      ring
    · by_cases hk : n = k
      · subst hk
        rw [if_neg h0, if_pos rfl, if_neg (by omega)]
        ring
      · by_cases h10 : n = 10
        · subst h10
          rw [hp10, if_neg (by omega), if_neg (by omega), if_pos rfl]
          ring
        · rw [hz n (by omega) (by omega) hk, if_neg h0, if_neg hk, if_neg h10]
          ring

lemma ten_frac (h3 : H3) {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 10)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (htri : ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ 1 + X ^ 10) :
    P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
  have hle := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR 1
  rcases (hp 1).eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rcases hle.eq_or_lt with h1 | h1
  · exact Or.inr h1
  exfalso
  by_cases hm : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ P.coeff i ≠ 0
  · exact h3 P Q hP hQ hp hq hp0 hq0 hd hR h0 h1 hm
  · push Not at hm
    apply htri (P.coeff 1) h0 h1
    exact eq_ten hP hd hp0 le_rfl (by norm_num) (fun i hi1 hi9 hik => hm i (by omega) hi9)

theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 P Q hP hQ hp hq hp0 hq0 h10 hlt hR hgap hPpal hQpal htrinom
  rcases Nat.lt_or_ge P.natDegree 11 with h11 | h11
  · have hd : P.natDegree = 10 := by omega
    have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
    have hz1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
      refine ten_frac h3 hP hQ hp hq hp0 hq0 hd hR' ?_
      intro b hb hb1
      have := htrinom 1 le_rfl (by omega) (Or.inl (one_dvd _)) b hb hb1
      rwa [hd] at this
    have hz9 : P.coeff 9 = 0 ∨ P.coeff 9 = 1 := by
      obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
      obtain ⟨hQr, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
      have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
      have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
      have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
          (P.reverse * Q.reverse).coeff n = 1 := by
        intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR' _
      have hdr10 : P.reverse.natDegree = 10 := by rw [hdr, hd]
      have rc : ∀ i, i ≤ 10 → P.reverse.coeff i = P.coeff (10 - i) := by
        intro i hi; rw [hcr i (by omega), hd]
      rw [show P.coeff 9 = P.reverse.coeff 1 by rw [rc 1 (by norm_num)]]
      refine ten_frac h3 hPr hQr hpr hqr hpr0 hqr0 hdr10 hRr ?_
      intro b hb hb1 heq
      have hc : ∀ j, j ≤ 10 → P.coeff (10 - j) = (1 + C b * X ^ 1 + X ^ 10 : ℝ[X]).coeff j := by
        intro j hj; rw [← heq, rc j hj]
      have hz : ∀ i, 1 ≤ i → i ≤ 9 → i ≠ 9 → P.coeff i = 0 := by
        intro i hi1 hi9 hi
        have := hc (10 - i) (by omega)
        rw [show 10 - (10 - i) = i by omega] at this
        rw [this]
        interval_cases i <;> first | exact absurd rfl hi | simp [coeff_one, coeff_X_pow]
      have hb9 : P.coeff 9 = b := by
        have := hc 1 (by norm_num)
        rw [this]; simp [coeff_one, coeff_X_pow]
      have := eq_ten hP hd hp0 (k := 9) (by norm_num) le_rfl hz
      rw [hb9] at this
      have ht := htrinom 9 (by norm_num) (by omega) (Or.inr (by rw [hd]; norm_num)) b hb hb1
      rw [hd] at ht
      exact ht this
    exact h1 P Q hP hQ hp hq hp0 hq0 hd hlt hR hgap hPpal hQpal htrinom hz1 hz9
  · exact h2 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal htrinom

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
