import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree 9: the second and second-to-last coefficients are 0 or 1

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `9 ≤ deg P < deg Q`, `P` not a divisible trinomial) whose product is a `0, 1`
polynomial with a zero coefficient below its degree, `P` is a `0, 1` polynomial.

`main` proves, with no hypothesis beyond `H1`, `H2`, that when `deg P = 9` the coefficients
`P_1` and `P_8` are already `0` or `1`:

* if `0 < P_1 < 1`, then `R_9 = Q_9 + P_1 Q_8 + ... + P_8 Q_1 + 1` forces every other term to vanish,
  so `Q_8 = Q_9 = P_8 = 0` and `P_i Q_{9-i} = 0` for `2 ≤ i ≤ 7`; each of the 64 resulting support
  patterns is refuted from `R_1, ..., R_10` alone (lemmas `b9_*`, linear certificates found by
  an LP search, checked here by `linarith`);
* `P_8` follows by applying the same lemma to the reversed pair `(P.reverse, Q.reverse)`.

What is left:

* `H1`: degree 9, with `P_1, P_8 ∈ {0, 1}` given;
* `H2`: the core with `10 ≤ deg P`.
-/

open Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Mathoverflow339137

-- Degree 9, P_1 fractional: the 64 support branches

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_e {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z4 z5 z6 z7
  have hA : 0 < 1 - a := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:e_1_0_0
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:e_2_0_1
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -a + a^2 - a^3 := by linear_combination h3 -- N:e_3_0_2
        linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), hq3, mul_nonneg ((hA).le) hq3]
      · obtain rfl : q3 = 1 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -a + a^2 - a^3 + a^4 := by linear_combination h4 -- N:e_4_0_3
          linarith [mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) (sub_nonneg.2 hQ2), hq4]
        · obtain rfl : q4 = 1 - a + a^2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -a + a^2 - a^3 + a^4 - a^5 := by linear_combination h5 -- N:e_5_0_4
            linarith [mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((pow_pos ha0 3).le) hq2, hq5]
          · obtain rfl : q5 = 1 - a + a^2 - a^3 + a^4 - a^5 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -a + a^2 - a^3 + a^4 - a^5 + a^6 := by linear_combination h6 -- N:e_6_0_5
              linarith [mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (hA), mul_nonneg ((pow_pos ha0 4).le) (sub_nonneg.2 hQ2), hq6]
            · obtain rfl : q6 = 1 - a + a^2 - a^3 + a^4 - a^5 + a^6 := by linear_combination h6
              rcases r7 with h7 | h7
              · obtain rfl : q7 = -a + a^2 - a^3 + a^4 - a^5 + a^6 - a^7 := by linear_combination h7 -- N:e_7_0_6
                linarith [mul_pos (ha0) (pow_pos hA 4), mul_pos (pow_pos ha0 2) (pow_pos hA 3), mul_pos (pow_pos ha0 3) (pow_pos hA 2), mul_pos (pow_pos ha0 4) (hA), mul_nonneg ((pow_pos ha0 5).le) hq2, hq7]
              · obtain rfl : q7 = 1 - a + a^2 - a^3 + a^4 - a^5 + a^6 - a^7 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (ha0) (pow_pos hA 5), mul_pos (pow_pos ha0 2) (pow_pos hA 4), mul_pos (pow_pos ha0 3) (pow_pos hA 3), mul_pos (pow_pos ha0 4) (pow_pos hA 2), mul_pos (pow_pos ha0 5) (hA), mul_nonneg ((pow_pos ha0 6).le) (sub_nonneg.2 hQ2), h8] -- N:e_8_0_7
                · linarith [pow_pos hA 6, mul_pos (ha0) (pow_pos hA 5), mul_pos (pow_pos ha0 2) (pow_pos hA 4), mul_pos (pow_pos ha0 3) (pow_pos hA 3), mul_pos (pow_pos ha0 4) (pow_pos hA 2), mul_pos (pow_pos ha0 5) (hA), mul_nonneg ((pow_pos ha0 6).le) hq2, h8] -- N:e_8_1_8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z4 z5 z6 z7 w2
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_1_0_9
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_2_0_10
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_3_0_11
        linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4 -- N:2_4_0_12
          linarith [mul_pos (pow_pos ha0 2) (s2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((s2).le) hq2, mul_nonneg ((mul_pos (ha0) (hA)).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a * p2^2 - 3 * a^2 * p2 - a^3 + 4 * a^3 * p2 + a^4 - a^5 := by linear_combination h5 -- N:2_5_0_13
            linarith [mul_pos (ha0) (pow_pos s2 2), mul_pos (mul_pos (ha0) (hA)) (s2), mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB2)) hq2, mul_nonneg ((ha0).le) hq4, mul_nonneg ((hA).le) (sub_nonneg.2 hQ4), hq5]
          · obtain rfl : q5 = 1 - p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a * p2^2 - 3 * a^2 * p2 - a^3 + 4 * a^3 * p2 + a^4 - a^5 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 - a + p2^2 + 2 * a * p2 + a^2 - p2^3 - 3 * a * p2^2 - 3 * a^2 * p2 - a^3 + 6 * a^2 * p2^2 + 4 * a^3 * p2 + a^4 - 5 * a^4 * p2 - a^5 + a^6 := by linear_combination h6 -- N:2_6_0_14
              linarith [mul_nonneg ((s2).le) (pow_nonneg hB2 3), mul_pos (hA) (pow_pos s2 3), mul_pos (pow_pos hA 3) (s2), mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 2), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2), mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((s2).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq2, mul_nonneg ((mul_pos (pow_pos hA 3) (s2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (hB2)) hq2, mul_nonneg ((mul_pos (pow_pos ha0 3) (s2)).le) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (hB2)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) (sub_nonneg.2 hQ3), mul_nonneg ((pow_pos s2 2).le) hq4, mul_nonneg (pow_nonneg hB2 2) (sub_nonneg.2 hQ4), mul_nonneg ((ha0).le) hq5, hq6]
            · obtain rfl : q6 = 1 - p2 - a + p2^2 + 2 * a * p2 + a^2 - p2^3 - 3 * a * p2^2 - 3 * a^2 * p2 - a^3 + 6 * a^2 * p2^2 + 4 * a^3 * p2 + a^4 - 5 * a^4 * p2 - a^5 + a^6 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos hA 3) (pow_pos s2 2), mul_pos (pow_pos hA 4) (s2), mul_pos (pow_pos ha0 2) (pow_pos hA 3), mul_pos (pow_pos ha0 3) (pow_pos s2 2), mul_pos (mul_pos (pow_pos ha0 3) (hA)) (s2), mul_pos (pow_pos ha0 3) (pow_pos hA 2), mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (hB2)) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 2)).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (pow_nonneg hB2 3)) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (hA)) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (pow_pos hA 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (pow_pos hA 2)) (s2)).le) hq2, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq3, mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (pow_nonneg hB2 2)) hq3, mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (pow_nonneg hB2 2)) hq3, mul_nonneg (pow_nonneg hB2 4) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2)).le) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (hB2)) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) (sub_nonneg.2 hQ4), mul_nonneg ((pow_pos s2 2).le) hq5, mul_nonneg ((mul_pos (hA) (s2)).le) hq5, mul_nonneg ((mul_pos (ha0) (hA)).le) hq5, h7] -- N:2_7_0_15
              · linarith [mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 3), mul_pos (ha0) (pow_pos hA 4), mul_pos (mul_pos (pow_pos ha0 2) (pow_pos hA 2)) (s2), mul_pos (pow_pos ha0 2) (pow_pos hA 3), mul_pos (pow_pos ha0 3) (pow_pos hA 2), mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 4)) hq1, mul_nonneg (mul_nonneg ((pow_pos s2 4).le) (hB2)) hq1, mul_nonneg (mul_nonneg ((pow_pos hA 4).le) (hB2)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s2 2)).le) hq2, mul_nonneg ((pow_pos hA 3).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 3) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (pow_pos hA 3)) (s2)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos hA 4)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 3) (s2)).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (ha0) (pow_pos s2 2)).le) hq4, mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) hq4, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) (sub_nonneg.2 hQ4), mul_nonneg (pow_nonneg hB2 2) hq5, mul_nonneg (mul_nonneg ((ha0).le) (hB2)) hq5, mul_nonneg ((hA).le) hq6, h7] -- N:2_7_1_16

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z4 z5 z6 z7 w3
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_1_0_17
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_2_0_18
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - a + a^2 - a^3 := by linear_combination h3 -- N:3_3_0_19
        linarith [s3, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 - a + 2 * a * p3 + a^2 - a^3 + a^4 := by linear_combination h4 -- N:3_4_0_20
          linarith [mul_pos (hA) (s3), mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p3 - a + 2 * a * p3 + a^2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 - a + 2 * a * p3 + a^2 - 3 * a^2 * p3 - a^3 + a^4 - a^5 := by linear_combination h5 -- N:3_5_0_21
            linarith [mul_pos (pow_pos hA 2) (s3), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s3), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((pow_pos ha0 3).le) hq2, hq5]
          · obtain rfl : q5 = 1 - p3 - a + 2 * a * p3 + a^2 - 3 * a^2 * p3 - a^3 + a^4 - a^5 := by linear_combination h5
            rcases r6 with h6 | h6
            · rcases r7 with h7 | h7
              · obtain rfl : q7 = -p3 + p3^2 + a * p3 - 2 * a * p3^2 - a^2 * p3 + a^3 * p3 - a^4 * p3 := by linear_combination h7 -- N:3_7_0_22
                linarith [mul_pos (ha0) (pow_pos s3 2), mul_pos (mul_pos (ha0) (hA)) (s3), mul_pos (pow_pos ha0 2) (s3), mul_nonneg ((mul_pos (pow_pos ha0 2) (s3)).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s3)).le) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (hA) (s3)).le) hq3, hq7]
              · obtain rfl : q7 = 1 - p3 + p3^2 + a * p3 - 2 * a * p3^2 - a^2 * p3 + a^3 * p3 - a^4 * p3 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (mul_pos (ha0) (hA)) (pow_pos s3 2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (hA), pow_pos ha0 4, mul_nonneg ((ha0).le) hq3, mul_nonneg ((mul_pos (pow_pos ha0 2) (s3)).le) hq3, mul_nonneg ((s3).le) hq5, h8] -- N:3_8_0_23
                · linarith [mul_pos (pow_pos hA 2) (pow_pos s3 2), mul_pos (pow_pos hA 3) (s3), pow_pos hA 4, mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos s3 2), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s3), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s3), mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) (hB3)) hq1, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB3)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (hB3)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s3)).le) hq3, mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) hq3, mul_nonneg (hB3) hq5, h6, h8] -- N:3_8_1_24
            · linarith [pow_nonneg hB3 3, mul_nonneg ((hA).le) (pow_nonneg hB3 3), mul_pos (hA) (pow_pos s3 3), mul_pos (pow_pos hA 2) (pow_pos s3 2), pow_pos hA 4, mul_pos (ha0) (pow_pos s3 3), mul_pos (mul_pos (ha0) (hA)) (pow_pos s3 2), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s3), mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos s3 2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s3), mul_pos (pow_pos ha0 3) (hA), mul_nonneg ((pow_pos ha0 4).le) hq2, mul_nonneg ((pow_pos hA 4).le) (sub_nonneg.2 hQ2), mul_nonneg ((hA).le) hq5, h6] -- N:3_6_1_25

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z5 z6 z7 w4
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_1_0_26
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:4_2_0_27
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -a + a^2 - a^3 := by linear_combination h3 -- N:4_3_0_28
        linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), hq3, mul_nonneg ((hA).le) hq3]
      · obtain rfl : q3 = 1 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - a + a^2 - a^3 + a^4 := by linear_combination h4 -- N:4_4_0_29
          linarith [mul_pos (hA) (s4), mul_pos (ha0) (s4), mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) (sub_nonneg.2 hQ2), hq4]
        · obtain rfl : q4 = 1 - p4 - a + a^2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (pow_pos hA 2) (s4), mul_pos (mul_pos (ha0) (hA)) (s4), mul_nonneg ((ha0).le) hq4, h5] -- N:4_5_0_30
          · linarith [mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s4), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((pow_pos hA 3).le) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos ha0 3).le) (sub_nonneg.2 hQ2), mul_nonneg ((hA).le) hq4, h5] -- N:4_5_1_31

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z4 z6 z7 w5
  have hA : 0 < 1 - a := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:5_1_0_32
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:5_2_0_33
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -a + a^2 - a^3 := by linear_combination h3 -- N:5_3_0_34
        linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), hq3, mul_nonneg ((hA).le) hq3]
      · obtain rfl : q3 = 1 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) (sub_nonneg.2 hQ2), h4] -- N:5_4_0_35
        · linarith [pow_pos hA 2, mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) hq2, h4] -- N:5_4_1_36

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z4 z5 z7 w6
  have hA : 0 < 1 - a := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:6_1_0_37
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:6_2_0_38
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (a)) h3] -- N:6_3_0_39
      · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ2), h3] -- N:6_3_1_40

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z4 z5 z6 w7
  have hA : 0 < 1 - a := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:7_1_0_41
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:7_2_0_42
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:7_2_1_43

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z4 z5 z6 z7 w2 w3
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_1_0_44
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_2_0_45
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_3_3_0_46
        linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 - p2 - a + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4 -- N:2_3_4_0_47
          linarith [mul_pos (hA) (s3), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p3 - p2 - a + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 - p2 - a + 2 * p2 * p3 + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a * p2^2 - 3 * a^2 * p3 - 3 * a^2 * p2 - a^3 + 4 * a^3 * p2 + a^4 - a^5 := by linear_combination h5 -- N:2_3_5_0_48
            linarith [mul_pos (pow_pos ha0 2) (s3), mul_nonneg ((s3).le) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB2)) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s2)).le) (sub_nonneg.2 hQ2), mul_nonneg ((s2).le) hq3, mul_nonneg ((mul_pos (ha0) (hA)).le) hq3, hq5]
          · obtain rfl : q5 = 1 - p3 - p2 - a + 2 * p2 * p3 + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a * p2^2 - 3 * a^2 * p3 - 3 * a^2 * p2 - a^3 + 4 * a^3 * p2 + a^4 - a^5 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (pow_pos s2 3), mul_pos (mul_pos (mul_pos (ha0) (hA)) (s2)) (s3), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2), mul_pos (mul_pos (pow_pos ha0 2) (s2)) (s3), mul_nonneg ((mul_pos (pow_pos s2 3) (s3)).le) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB2)) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (hB2)) hq2, mul_nonneg ((mul_pos (hA) (pow_pos s2 3)).le) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 2)).le) (sub_nonneg.2 hQ2), mul_nonneg ((s3).le) hq3, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq3, mul_nonneg ((mul_pos (hA) (s2)).le) hq3, mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) hq3, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) hq3, mul_nonneg ((ha0).le) hq5, h6] -- N:2_3_6_0_49
            · linarith [mul_pos (pow_pos hA 3) (pow_pos s3 2), mul_pos (pow_pos hA 4) (s3), mul_pos (pow_pos ha0 2) (pow_pos hA 3), mul_nonneg (mul_nonneg (pow_nonneg hB2 4) (hB3)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (pow_nonneg hB2 2)) ((s3).le)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) ((s3).le)) (hB3)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) ((pow_pos s3 2).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s3 2)).le) (hB3)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB2)) ((pow_pos s3 2).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (pow_pos hA 2) (s2)) (s3)).le) (hB3)) hq1, mul_nonneg ((mul_pos (mul_pos (pow_pos hA 2) (pow_pos s2 2)) (s3)).le) hq1, mul_nonneg ((mul_pos (mul_pos (pow_pos hA 3) (s2)) (s3)).le) hq1, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) ((s3).le)) (hB3)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (pow_nonneg hB2 2)) (hB3)) hq1, mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) (pow_nonneg hB2 2)) hq1, mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (pow_nonneg hB2 2)) hq1, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (s3)).le) (hB3)) hq2, mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) (hB3)) hq2, mul_nonneg ((mul_pos (hA) (pow_pos s2 3)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) (hB3)) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s2 2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s2 2)).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (pow_nonneg hB3 2)) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos s3 2)).le) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((s3).le)) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (hB3)) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s3)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) ((s3).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) ((pow_pos s3 2).le)) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (pow_nonneg hB2 3)) hq2, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 2)).le) (hB3)) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (pow_pos hA 2)) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos hA 3)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos hA 3)).le) (hB2)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (pow_nonneg hB2 2)) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) (hB2)) ((s3).le)) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (pow_pos hA 3)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 3) (s3)).le) (hB3)) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 3) (hA)) (s3)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 3) (hA)).le) (hB2)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB2)) (hB3)) hq3, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (pow_nonneg hB2 2)) hq3, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB2)) hq3, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (pow_nonneg hB3 2)) hq3, mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (pow_nonneg hB3 2)) hq3, h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (a)) h6] -- N:2_3_6_1_50

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z5 z6 z7 w2 w4
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_1_0_51
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_4_2_0_52
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_4_3_0_53
        linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4 -- N:2_4_4_0_54
          linarith [mul_pos (hA) (s4), mul_pos (ha0) (s4), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 - a + p2^2 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (pow_pos hA 2) (s4), mul_pos (ha0) (pow_pos s2 2), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (mul_pos (ha0) (hA)) (s2), mul_nonneg ((mul_pos (hA) (s2)).le) hq2, mul_nonneg ((ha0).le) hq4, h5] -- N:2_4_5_0_55
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 - p2 + 2 * p2 * p4 + p2^2 + a * p4 + a * p2 - p2^3 - 2 * a * p2^2 - a^2 * p4 - a^2 * p2 + 3 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (mul_pos (mul_pos (ha0) (hA)) (s2)) (s4), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s4), mul_pos (mul_pos (pow_pos ha0 2) (s2)) (s4), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s4), mul_nonneg ((mul_pos (hA) (s4)).le) hq2, mul_nonneg ((ha0).le) hq6, h7] -- N:2_4_7_0_56
              · linarith [mul_nonneg ((hA).le) (pow_nonneg hB4 2), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) (hB4), mul_pos (mul_pos (hA) (s2)) (pow_pos s4 2), mul_pos (mul_pos (pow_pos hA 2) (s2)) (s4), mul_pos (pow_pos hA 3) (s4), mul_pos (pow_pos hA 3) (s2), pow_pos hA 4, mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s2), mul_pos (pow_pos ha0 3) (hA), pow_pos ha0 4, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg ((s2).le) hq2, mul_nonneg ((mul_pos (ha0) (s4)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s4 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (s2)) (s4)).le) hq2, mul_nonneg ((pow_pos ha0 4).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 3) (s4)).le) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos hA 4).le) (sub_nonneg.2 hQ2), mul_nonneg (hB4) hq3, mul_nonneg (pow_nonneg hB4 2) hq3, mul_nonneg (pow_nonneg hB2 3) (sub_nonneg.2 hQ3), mul_nonneg ((pow_pos s2 3).le) (sub_nonneg.2 hQ3), hq4, mul_nonneg ((s4).le) hq4, mul_nonneg ((s2).le) hq4, mul_nonneg ((mul_pos (hA) (s4)).le) hq4, mul_nonneg ((mul_pos (ha0) (s2)).le) hq4, mul_nonneg ((hA).le) hq6, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, h7] -- N:2_4_7_1_57
            · obtain rfl : q6 = 1 - p4 - p2 + 2 * p2 * p4 + p2^2 + a * p4 + a * p2 - p2^3 - 2 * a * p2^2 - a^2 * p4 - a^2 * p2 + 3 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (hB4), mul_pos (mul_pos (ha0) (pow_pos s2 2)) (s4), mul_pos (mul_pos (mul_pos (ha0) (hA)) (s2)) (s4), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s4), mul_pos (ha0) (pow_pos hA 3), mul_pos (mul_pos (pow_pos ha0 2) (s2)) (s4), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s4), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s4), mul_pos (pow_pos ha0 3) (s2), mul_pos (pow_pos ha0 3) (hA), hq2, mul_nonneg ((s2).le) hq2, mul_nonneg ((pow_pos s2 2).le) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB2)) hq2, mul_nonneg ((pow_pos hA 4).le) hq2, mul_nonneg (mul_nonneg ((ha0).le) (hB4)) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) hq2, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ2), mul_nonneg (pow_nonneg hB2 2) hq3, mul_nonneg ((pow_pos hA 3).le) hq3, mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) hq3, mul_nonneg (mul_nonneg ((s2).le) (hB2)) (sub_nonneg.2 hQ3), h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h7] -- N:2_4_7_0_58
              · linarith [mul_pos (pow_pos hA 3) (s2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s4), mul_pos (pow_pos ha0 3) (hA), mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s2 2)).le) hq1, mul_nonneg ((s2).le) hq2, mul_nonneg ((mul_pos (ha0) (s4)).le) hq2, mul_nonneg ((mul_pos (ha0) (s2)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (ha0) (hA)).le) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s2)).le) hq2, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos hA 3).le) (sub_nonneg.2 hQ3), mul_nonneg ((hA).le) hq4, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ6), h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h7] -- N:2_4_7_1_59

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z4 z6 z7 w2 w5
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_5_1_0_60
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_5_2_0_61
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_5_3_0_62
        linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · rcases r5 with h5 | h5
          · obtain rfl : q5 = -p5 - p2 + p2^2 + a * p2 - 2 * a * p2^2 - a^2 * p2 + a^3 * p2 := by linear_combination h5 -- N:2_5_5_0_63
            linarith [mul_pos (hA) (s5), mul_pos (ha0) (s5), mul_nonneg ((s2).le) hq3, hq5]
          · obtain rfl : q5 = 1 - p5 - p2 + p2^2 + a * p2 - 2 * a * p2^2 - a^2 * p2 + a^3 * p2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p5 - a + 2 * a * p5 + a * p2 - a * p2^2 - a^2 * p2 + 2 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6 -- N:2_5_6_0_64
              linarith [mul_pos (pow_pos hA 2) (s5), mul_pos (ha0) (pow_pos hA 2), mul_nonneg ((pow_pos ha0 2).le) (hB5), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((pow_pos s2 2).le) hq2, hq6, congrArg (HMul.hMul (p2)) h4]
            · obtain rfl : q6 = 1 - p5 - a + 2 * a * p5 + a * p2 - a * p2^2 - a^2 * p2 + 2 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6 -- N:2_5_6_1_65
              linarith [mul_pos (pow_pos ha0 2) (s2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((s2).le) hq2, mul_nonneg ((mul_pos (ha0) (hA)).le) hq2, h4]
        · linarith [mul_pos (hA) (pow_pos s2 2), mul_pos (pow_pos hA 2) (s2), pow_pos hA 3, mul_pos (mul_pos (ha0) (hA)) (s2), mul_pos (ha0) (pow_pos hA 2), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ1), mul_nonneg (pow_nonneg hB2 2) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB2)) hq2, mul_nonneg ((pow_pos hA 3).le) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB2)) hq2, h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (a)) h4] -- N:2_5_4_1_66

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z4 z5 z7 w2 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_6_1_0_67
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_6_2_0_68
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, h3] -- N:2_6_3_0_69
      · linarith [mul_pos (ha0) (s2), mul_pos (ha0) (hA), mul_nonneg ((hA).le) hq2, h3] -- N:2_6_3_1_70

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z4 z5 z6 w2 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_7_1_0_71
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_7_2_0_72
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 + a * p2 := by linear_combination h3 -- N:2_7_3_0_73
        linarith [mul_pos (hA) (s2), hq3]
      · obtain rfl : q3 = 1 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -a + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_7_4_0_74
          linarith [pow_pos ha0 2, mul_nonneg (mul_nonneg ((ha0).le) (hB2)) hq1, hq4]
        · obtain rfl : q4 = 1 - a + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p2 - a + p2^2 + a^2 - a * p2^2 - a^2 * p2 + a^3 * p2 := by linear_combination h5 -- N:2_7_5_0_75
            linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg (mul_nonneg ((hA).le) (hB2)) hq1, hq5, h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a * p2)) h2]
          · obtain rfl : q5 = 1 - p2 - a + p2^2 + a^2 - a * p2^2 - a^2 * p2 + a^3 * p2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 - a + 2 * a * p2 + a^2 - 2 * a * p2^2 - a^3 + 2 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6 -- N:2_7_6_0_76
              linarith [pow_pos hA 3, mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB2)) (sub_nonneg.2 hQ1), mul_nonneg ((pow_pos hA 3).le) hq3, hq6, h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a^2 * p2)) h2]
            · obtain rfl : q6 = 1 - p2 - a + 2 * a * p2 + a^2 - 2 * a * p2^2 - a^3 + 2 * a^2 * p2^2 + a^3 * p2 - a^4 * p2 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos hA 3) (s7), pow_pos hA 4, mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s7), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s7), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s7), mul_pos (pow_pos ha0 3) (hA), pow_pos ha0 4, mul_nonneg (pow_nonneg hB2 4) hq1, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 3)) hq1, mul_nonneg ((mul_pos (pow_pos ha0 2) (pow_pos s2 2)).le) hq3, h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (p2^3)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a * p2^3)) h2, congrArg (HMul.hMul (a^2)) h2, congrArg (HMul.hMul (a^3 * p2)) h2, h7] -- N:2_7_7_0_77
              · rcases r8 with h8 | h8
                · linarith [mul_pos (pow_pos hA 3) (s7), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s7), mul_pos (pow_pos ha0 2) (pow_pos s2 2), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s7), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_nonneg ((mul_pos (ha0) (pow_pos s2 3)).le) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) (hB2)) hq3, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB2)) hq3, mul_nonneg ((mul_pos (ha0) (pow_pos s2 3)).le) hq3, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ3), h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (p2^3)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a * p2^3)) h2, congrArg (HMul.hMul (a^2)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, congrArg (HMul.hMul (a^2 * p2^2)) h2, h8] -- N:2_7_8_0_78
                · linarith [mul_pos (pow_pos hA 3) (s2), pow_pos hA 4, mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 2), mul_pos (mul_pos (pow_pos ha0 2) (s2)) (s7), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s7), mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_pos (pow_pos ha0 3) (s7), mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB7)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (hB2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 3)) hq3, mul_nonneg ((mul_pos (hA) (pow_pos s2 3)).le) hq3, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB2)) (sub_nonneg.2 hQ3), h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a^2)) h2, congrArg (HMul.hMul (a^2 * p7)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, congrArg (HMul.hMul (a^2 * p2^2)) h2, congrArg (HMul.hMul (a^3 * p2)) h2, h7, h8] -- N:2_7_8_1_79

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z5 z6 z7 w3 w4
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_1_0_80
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_4_2_0_81
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - a + a^2 - a^3 := by linear_combination h3 -- N:3_4_3_0_82
        linarith [s3, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 - a + 2 * a * p3 + a^2 - a^3 + a^4 := by linear_combination h4 -- N:3_4_4_0_83
          linarith [mul_pos (hA) (s4), mul_pos (hA) (s3), mul_pos (ha0) (s4), mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 - a + 2 * a * p3 + a^2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (pow_pos hA 2) (s4), mul_pos (pow_pos hA 2) (s3), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (mul_pos (ha0) (hA)) (s3), mul_pos (pow_pos ha0 2) (s3), mul_nonneg ((ha0).le) hq4, h5] -- N:3_4_5_0_84
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s4), mul_nonneg ((mul_pos (ha0) (s4)).le) (sub_nonneg.2 hQ1), mul_nonneg ((s3).le) hq3, h6] -- N:3_4_6_0_85
            · linarith [mul_pos (hA) (pow_pos s3 2), mul_pos (ha0) (pow_pos s3 2), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg ((mul_pos (pow_pos hA 2) (s3)).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((ha0).le) (hB3)) hq3, hq4, h6, congrArg (HMul.hMul (a)) h6] -- N:3_4_6_1_86

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z4 z6 z7 w3 w5
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_5_1_0_87
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_5_2_0_88
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - a + a^2 - a^3 := by linear_combination h3 -- N:3_5_3_0_89
        linarith [s3, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s3), mul_nonneg ((ha0).le) hq3, h4] -- N:3_5_4_0_90
        · linarith [mul_pos (ha0) (s3), mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) (sub_nonneg.2 hQ1), mul_nonneg ((hA).le) hq3, h4] -- N:3_5_4_1_91

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z4 z5 z7 w3 w6
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_6_1_0_92
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_6_2_0_93
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((ha0).le) hq2, h3] -- N:3_6_3_0_94
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 + a * p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 + 2 * a * p3 - 2 * a^2 * p3 := by linear_combination h5 -- N:3_6_5_0_95
            linarith [s3, mul_nonneg ((ha0).le) hq4, hq5]
          · obtain rfl : q5 = 1 - p3 + 2 * a * p3 - 2 * a^2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s6), mul_pos (ha0) (s6), mul_nonneg ((ha0).le) hq5, h6] -- N:3_6_6_0_96
            · linarith [mul_pos (hA) (s3), hq4] -- N:3_6_6_1_97
        · obtain rfl : q4 = 1 - p3 + a * p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 - a + 2 * a * p3 - 2 * a^2 * p3 := by linear_combination h5 -- N:3_6_5_0_98
            linarith [mul_pos (ha0) (s3), mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ4), hq5, mul_nonneg ((hA).le) hq5]
          · obtain rfl : q5 = 1 - p3 - a + 2 * a * p3 - 2 * a^2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s6), mul_pos (ha0) (s6), mul_nonneg ((ha0).le) hq5, h6] -- N:3_6_6_0_99
            · rcases r7 with h7 | h7
              · obtain rfl : q7 = -p6 - p3 + p3^2 + a * p6 - a * p3^2 := by linear_combination h7 -- N:3_6_7_0_100
                linarith [mul_pos (hA) (s6), mul_pos (ha0) (s3), mul_nonneg (mul_nonneg ((s3).le) (hB3)) hq1, hq7]
              · obtain rfl : q7 = 1 - p6 - p3 + p3^2 + a * p6 - a * p3^2 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [pow_pos hA 2, pow_pos ha0 2, mul_nonneg (mul_nonneg ((ha0).le) (hB6)) hq1, mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((ha0).le) (hB3)) (sub_nonneg.2 hQ2), mul_nonneg ((s3).le) hq5, mul_nonneg ((hA).le) hq5, mul_nonneg ((ha0).le) hq7, h3, congrArg (HMul.hMul (p3)) h3, h6, h8] -- N:3_6_8_0_101
                · rcases r9 with h9 | h9
                  · linarith [h9] -- N:3_6_9_0_102
                  · rcases r10 with h10 | h10
                    · obtain rfl : q10 = -1 - p6 - p3 + a + 2 * p3 * p6 + p3^2 - p3^3 - 2 * a * p3 * p6 + a * p3^3 := by linear_combination h10 -- N:3_6_10_0_103
                      linarith [pow_pos hA 2, mul_pos (ha0) (s6), mul_pos (ha0) (hA), mul_nonneg (mul_nonneg (hB3) ((s6).le)) hq1, mul_nonneg ((s3).le) hq7, hq10]
                    · obtain rfl : q10 = -p6 - p3 + a + 2 * p3 * p6 + p3^2 - p3^3 - 2 * a * p3 * p6 + a * p3^3 := by linear_combination h10 -- N:3_6_10_1_104
                      linarith [mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s3), mul_nonneg (mul_nonneg ((pow_pos s3 2).le) (hB6)) hq1, mul_nonneg (mul_nonneg ((s3).le) (pow_nonneg hB3 2)) (sub_nonneg.2 hQ1), mul_nonneg (pow_nonneg hB3 3) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB6)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos ha0 3).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((s3).le) (pow_nonneg hB3 2)) (sub_nonneg.2 hQ4), mul_nonneg (mul_nonneg ((s3).le) (hB3)) hq5, mul_nonneg (mul_nonneg ((hA).le) (hB3)) hq5, mul_nonneg ((mul_pos (hA) (s3)).le) hq7, hq10, mul_nonneg ((s3).le) hq10, mul_nonneg ((ha0).le) hq10, h3, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p3^2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p6)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a^2)) h3, h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (a)) h6, h8, congrArg (HMul.hMul (p3)) h8, congrArg (HMul.hMul (a)) h8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z4 z5 z6 w3 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_7_1_0_105
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_7_2_0_106
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_7_2_1_107

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z6 z7 w4 w5
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_5_1_0_108
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:4_5_2_0_109
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -a + a^2 - a^3 := by linear_combination h3 -- N:4_5_3_0_110
        linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), hq3, mul_nonneg ((hA).le) hq3]
      · obtain rfl : q3 = 1 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s4), mul_pos (ha0) (s4), mul_pos (ha0) (hA), mul_nonneg ((pow_pos ha0 2).le) (sub_nonneg.2 hQ2), h4] -- N:4_5_4_0_111
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, h5] -- N:4_5_5_0_112
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p5 - p4 + a * p5 + a * p4 - a^2 * p4 := by linear_combination h6 -- N:4_5_6_0_113
              linarith [hA, mul_nonneg ((s4).le) (sub_nonneg.2 hQ1), hq6, h5, congrArg (HMul.hMul (a)) h5]
            · obtain rfl : q6 = 1 - p5 - p4 + a * p5 + a * p4 - a^2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · obtain rfl : q7 = -p5 - p4 - a + 2 * a * p5 + 2 * a * p4 - 2 * a^2 * p5 - 2 * a^2 * p4 + 2 * a^3 * p4 := by linear_combination h7 -- N:4_5_7_0_114
                linarith [mul_pos (hA) (s5), mul_pos (hA) (s4), pow_pos ha0 2, mul_nonneg (mul_nonneg ((ha0).le) (hB4)) (sub_nonneg.2 hQ1), hq7, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a^2)) h5]
              · obtain rfl : q7 = 1 - p5 - p4 - a + 2 * a * p5 + 2 * a * p4 - 2 * a^2 * p5 - 2 * a^2 * p4 + 2 * a^3 * p4 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (hA) (pow_pos s5 2), mul_pos (pow_pos hA 2) (s5), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB5 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB5)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos hA 3).le) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (ha0) (pow_pos s5 2)).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (hB4) ((s5).le)) hq3, mul_nonneg ((s5).le) hq7, mul_nonneg (hB4) hq7, mul_nonneg ((ha0).le) hq7, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a^2)) h5, congrArg (HMul.hMul (a^2 * p5)) h5, congrArg (HMul.hMul (a^2 * p4)) h5, congrArg (HMul.hMul (a^3)) h5, h8] -- N:4_5_8_0_115
                · linarith [mul_pos (mul_pos (hA) (s4)) (s5), mul_pos (pow_pos hA 2) (s4), pow_pos hA 3, mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (ha0) (pow_pos hA 2), pow_pos ha0 3, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB5)) hq1, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB4 2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB5)) hq2, mul_nonneg ((pow_pos hA 3).le) hq2, mul_nonneg ((pow_pos ha0 2).le) hq6, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a * p4)) h5, congrArg (HMul.hMul (a^3)) h5, h8] -- N:4_5_8_1_116

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z5 z7 w4 w6
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_6_1_0_117
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:4_6_2_0_118
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (a)) h3] -- N:4_6_3_0_119
      · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ2), h3] -- N:4_6_3_1_120

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z5 z6 w4 w7
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_7_1_0_121
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:4_7_2_0_122
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:4_7_2_1_123

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z4 z7 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:5_6_1_0_124
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:5_6_2_0_125
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (a)) h3] -- N:5_6_3_0_126
      · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ2), h3] -- N:5_6_3_1_127

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z4 z6 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:5_7_1_0_128
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:5_7_2_0_129
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:5_7_2_1_130

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z4 z5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:6_7_1_0_131
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:6_7_2_0_132
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:6_7_2_1_133

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z5 z6 z7 w2 w3 w4
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_1_0_134
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_4_2_0_135
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_3_4_3_0_136
        linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 - p2 - a + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4 -- N:2_3_4_4_0_137
          linarith [mul_pos (hA) (s4), mul_pos (hA) (s3), mul_pos (ha0) (s4), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 - p2 - a + p2^2 + 2 * a * p3 + 2 * a * p2 + a^2 - 3 * a^2 * p2 - a^3 + a^4 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (pow_pos hA 2) (s4), mul_pos (mul_pos (ha0) (hA)) (s4), mul_nonneg ((s3).le) hq2, mul_nonneg ((s2).le) hq3, mul_nonneg ((ha0).le) hq4, h5] -- N:2_3_4_5_0_138
          · rcases r6 with h6 | h6
            · linarith [mul_nonneg (mul_nonneg ((mul_pos (s2) (s3)).le) (hB3)) (hB4), mul_pos (mul_pos (hA) (pow_pos s2 2)) (pow_pos s3 2), mul_nonneg ((mul_pos (mul_pos (pow_pos hA 2) (s3)) (s4)).le) (hB4), mul_pos (mul_pos (pow_pos hA 2) (pow_pos s3 2)) (s4), mul_pos (mul_pos (ha0) (pow_pos s2 2)) (pow_pos s3 2), mul_pos (mul_pos (mul_pos (ha0) (hA)) (s3)) (pow_pos s4 2), mul_pos (mul_pos (mul_pos (ha0) (hA)) (pow_pos s3 2)) (s4), mul_pos (mul_pos (mul_pos (ha0) (hA)) (s2)) (pow_pos s3 2), mul_pos (mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s3)) (s4), mul_pos (mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2)) (s3), mul_pos (mul_pos (pow_pos ha0 2) (s3)) (pow_pos s4 2), mul_pos (mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s3)) (s4), mul_pos (mul_pos (mul_pos (pow_pos ha0 2) (hA)) (s2)) (s3), mul_pos (mul_pos (pow_pos ha0 3) (s3)) (s4), mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((s3).le)) ((pow_pos s4 2).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (ha0) (s2)) (s3)).le) (pow_nonneg hB4 2)) hq1, mul_nonneg ((pow_pos s4 2).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((s3).le) (hB3)) ((s4).le)) hq2, mul_nonneg ((mul_pos (s2) (s4)).le) hq2, mul_nonneg ((mul_pos (s2) (pow_pos s4 2)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (s2) (s3)).le) (hB3)) hq2, mul_nonneg ((mul_pos (pow_pos s2 2) (s4)).le) hq2, mul_nonneg ((mul_pos (pow_pos s2 3) (s3)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB3)) ((s4).le)) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos hA 2) (s2)) (s4)).le) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (s3)) (s4)).le) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 3) (hA)) (s4)).le) hq2, mul_nonneg ((pow_pos s3 3).le) hq3, mul_nonneg (mul_nonneg (hB2) ((s3).le)) hq3, mul_nonneg (mul_nonneg (mul_nonneg (hB2) ((s3).le)) ((s4).le)) hq3, mul_nonneg (mul_nonneg (hB2) ((pow_pos s3 2).le)) hq3, mul_nonneg (mul_nonneg ((mul_pos (s2) (s3)).le) (hB4)) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) ((s3).le)) hq3, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (s3)).le) (hB4)) hq3, mul_nonneg ((mul_pos (mul_pos (ha0) (s3)) (s4)).le) hq3, mul_nonneg ((mul_pos (ha0) (pow_pos s3 2)).le) hq3, mul_nonneg ((mul_pos (mul_pos (pow_pos ha0 2) (s3)) (s4)).le) hq3, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB3 2)) hq4, mul_nonneg ((mul_pos (pow_pos s2 2) (s4)).le) hq4, mul_nonneg ((pow_pos s2 3).le) hq4, mul_nonneg ((mul_pos (mul_pos (hA) (s3)) (s4)).le) hq4, mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (s3)).le) hq4, mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) hq4, mul_nonneg ((mul_pos (pow_pos hA 2) (s4)).le) hq4, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) hq4, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB3)) ((s4).le)) hq4, congrArg (HMul.hMul (p3 * p4)) h5, congrArg (HMul.hMul (p2 * p3)) h5, h6, congrArg (HMul.hMul (p4)) h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p3^2)) h6, congrArg (HMul.hMul (p2)) h6, congrArg (HMul.hMul (p2 * p4)) h6, congrArg (HMul.hMul (p2 * p3)) h6, congrArg (HMul.hMul (p2^2)) h6, congrArg (HMul.hMul (a)) h6, congrArg (HMul.hMul (a * p3)) h6, congrArg (HMul.hMul (a * p2)) h6, congrArg (HMul.hMul (a^2)) h6] -- N:2_3_4_6_0_139
            · linarith [mul_pos (hA) (pow_pos s3 2), mul_pos (mul_pos (hA) (s2)) (s4), mul_pos (mul_pos (ha0) (s2)) (s4), mul_pos (mul_pos (ha0) (hA)) (s4), mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (s3)).le) hq1, mul_nonneg ((s2).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s3)).le) hq2, mul_nonneg (mul_nonneg ((ha0).le) (hB3)) hq3, mul_nonneg (hB2) hq4, h6] -- N:2_3_4_6_1_140

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z4 z6 z7 w2 w3 w5
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_5_1_0_141
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_5_2_0_142
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_3_5_3_0_143
        linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s3), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, h4] -- N:2_3_5_4_0_144
        · linarith [mul_pos (ha0) (s3), mul_nonneg (mul_nonneg ((ha0).le) (hB2)) hq2, mul_nonneg ((mul_pos (hA) (s2)).le) (sub_nonneg.2 hQ2), mul_nonneg ((hA).le) hq3, h4] -- N:2_3_5_4_1_145

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z4 z5 z7 w2 w3 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_6_1_0_146
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_6_2_0_147
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, h3] -- N:2_3_6_3_0_148
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 - p2 + p2^2 + a * p3 + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_3_6_4_0_149
          linarith [mul_pos (hA) (s3), mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p3 - p2 + p2^2 + a * p3 + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 - a + p2 * p3 + 2 * a * p3 + a * p2 - a * p2^2 - 2 * a^2 * p3 - a^2 * p2 + a^3 * p2 := by linear_combination h5 -- N:2_3_6_5_0_150
            linarith [mul_pos (mul_pos (ha0) (hA)) (s2), mul_pos (pow_pos ha0 2) (s3), mul_pos (pow_pos ha0 2) (hA), pow_pos ha0 3, mul_nonneg ((s3).le) hq2, mul_nonneg (hB2) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s3)).le) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (s3)).le) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB3)) (sub_nonneg.2 hQ2), hq5, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a^2)) h3]
          · obtain rfl : q5 = 1 - p3 - a + p2 * p3 + 2 * a * p3 + a * p2 - a * p2^2 - 2 * a^2 * p3 - a^2 * p2 + a^3 * p2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (pow_pos hA 2) (s6), mul_pos (mul_pos (ha0) (hA)) (s6), mul_pos (pow_pos ha0 2) (s6), mul_nonneg ((s2).le) hq4, mul_nonneg ((ha0).le) hq5, h6] -- N:2_3_6_6_0_151
            · rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos s2 2) (s3), mul_pos (hA) (pow_pos s2 2), mul_pos (pow_pos hA 2) (s6), mul_pos (ha0) (pow_pos s2 2), mul_pos (mul_pos (ha0) (hA)) (s6), mul_pos (mul_pos (ha0) (hA)) (s3), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (hA), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg ((pow_pos s2 3).le) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB3 2)) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s3 2)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((s3).le)) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s3)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) hq2, mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos s3 2).le) hq4, mul_nonneg (mul_nonneg (hB2) ((s3).le)) hq4, mul_nonneg ((mul_pos (hA) (s3)).le) hq4, mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ4), mul_nonneg (mul_nonneg ((s2).le) (hB3)) (sub_nonneg.2 hQ4), mul_nonneg ((s2).le) hq5, h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a^2)) h3, h7] -- N:2_3_6_7_0_152
              · rcases r8 with h8 | h8
                · linarith [mul_nonneg (pow_nonneg hB3 2) ((pow_pos s6 2).le), mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) ((s6).le), mul_pos (hA) (pow_pos s3 3), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) (hB3), mul_pos (mul_pos (hA) (s2)) (pow_pos s3 2), mul_pos (pow_pos hA 2) (pow_pos s6 2), mul_pos (mul_pos (pow_pos hA 2) (s2)) (s3), mul_pos (pow_pos hA 3) (s6), mul_pos (mul_pos (ha0) (s3)) (pow_pos s6 2), mul_pos (mul_pos (ha0) (hA)) (pow_pos s6 2), mul_pos (mul_pos (ha0) (hA)) (pow_pos s3 2), mul_pos (mul_pos (mul_pos (ha0) (hA)) (s2)) (s3), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s3), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (s2), mul_pos (ha0) (pow_pos hA 3), mul_pos (pow_pos ha0 2) (pow_pos s6 2), mul_pos (pow_pos ha0 3) (s6), mul_pos (pow_pos ha0 3) (hA), mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 2) (hB3)) (hB6)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) (pow_nonneg hB3 2)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 3) (hB3)) hq1, mul_nonneg (mul_nonneg ((mul_pos (s2) (s3)).le) (pow_nonneg hB6 2)) hq1, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 3)) hq1, mul_nonneg (mul_nonneg ((mul_pos (hA) (s3)).le) (pow_nonneg hB6 2)) hq1, mul_nonneg (mul_nonneg ((mul_pos (hA) (s3)).le) (pow_nonneg hB3 2)) hq1, mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (pow_nonneg hB2 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (hB2) ((s3).le)) ((pow_pos s6 2).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB3)) ((s6).le)) (sub_nonneg.2 hQ1), mul_nonneg ((s6).le) hq2, mul_nonneg ((pow_pos s6 2).le) hq2, mul_nonneg (mul_nonneg (hB3) ((s6).le)) hq2, mul_nonneg (mul_nonneg (pow_nonneg hB2 3) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB2)) ((s6).le)) hq2, mul_nonneg ((mul_pos (mul_pos (hA) (s3)) (pow_pos s6 2)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) (hB3)) (hB6)) hq2, mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) ((s6).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) ((s3).le)) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB3)) ((s6).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) (hB3)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB3)) ((s6).le)) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s3)).le) (hB3)) hq2, mul_nonneg ((mul_pos (pow_pos ha0 3) (s6)).le) hq2, mul_nonneg ((mul_pos (pow_pos ha0 3) (s3)).le) hq2, mul_nonneg (mul_nonneg (pow_nonneg hB3 2) ((pow_pos s6 2).le)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((s3).le) (hB3)) (pow_nonneg hB6 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((s6).le)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB3)) ((pow_pos s6 2).le)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (hA) (s3)).le) (pow_nonneg hB6 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB3)) (pow_nonneg hB6 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB2)) ((s3).le)) (sub_nonneg.2 hQ4), mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) (sub_nonneg.2 hQ4), mul_nonneg ((mul_pos (pow_pos ha0 2) (s6)).le) (sub_nonneg.2 hQ4), mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ5), h3, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p3 * p6)) h3, congrArg (HMul.hMul (p3 * p6^2)) h3, congrArg (HMul.hMul (p3^2)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p6)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2 * p3 * p6)) h3, congrArg (HMul.hMul (p2 * p3^2)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (p2^2 * p3)) h3, congrArg (HMul.hMul (p2^3)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p6)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a * p3 * p6)) h3, congrArg (HMul.hMul (a * p3^2)) h3, congrArg (HMul.hMul (a * p2)) h3, congrArg (HMul.hMul (a * p2 * p6)) h3, congrArg (HMul.hMul (a * p2 * p3)) h3, congrArg (HMul.hMul (a * p2^2)) h3, congrArg (HMul.hMul (a^2)) h3, congrArg (HMul.hMul (a^2 * p6)) h3, congrArg (HMul.hMul (a^2 * p3)) h3, congrArg (HMul.hMul (a^2 * p2)) h3, h6, congrArg (HMul.hMul (p6)) h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p2)) h6, congrArg (HMul.hMul (a)) h6, h7, congrArg (HMul.hMul (p6)) h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (a)) h7, h8, congrArg (HMul.hMul (p6)) h8, congrArg (HMul.hMul (p3)) h8, congrArg (HMul.hMul (p2)) h8, congrArg (HMul.hMul (a)) h8] -- N:2_3_6_8_0_153
                · linarith [mul_pos (mul_pos (pow_pos s2 4) (s3)) (s6), mul_pos (pow_pos s2 4) (pow_pos s3 2), mul_pos (mul_pos (hA) (pow_pos s2 4)) (s6), mul_pos (hA) (pow_pos s2 5), mul_pos (pow_pos hA 2) (pow_pos s2 4), mul_pos (mul_pos (ha0) (pow_pos s2 4)) (s6), mul_pos (mul_pos (ha0) (pow_pos s2 4)) (s3), mul_pos (mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 3)) (s6), mul_pos (mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 3)) (s3), mul_pos (mul_pos (ha0) (hA)) (pow_pos s2 4), mul_pos (mul_pos (ha0) (pow_pos hA 2)) (pow_pos s2 3), mul_pos (mul_pos (pow_pos ha0 2) (pow_pos s2 3)) (s6), mul_pos (pow_pos ha0 3) (pow_pos s3 3), mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (hB2)) (hB6), mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (hB2)) (pow_nonneg hB6 2), mul_nonneg (mul_nonneg ((pow_pos ha0 3).le) (pow_nonneg hB2 2)) (hB6), mul_pos (mul_pos (pow_pos ha0 3) (pow_pos s2 2)) (s3), mul_pos (mul_pos (pow_pos ha0 4) (hA)) (s2), mul_pos (pow_pos ha0 4) (pow_pos hA 2), mul_pos (pow_pos ha0 5) (s2), mul_pos (pow_pos ha0 5) (hA), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s2 4).le) (hB2)) (hB3)) hq1, mul_nonneg (mul_nonneg ((pow_pos ha0 4).le) (pow_nonneg hB6 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB2)) ((s3).le)) (pow_nonneg hB3 3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (hB2)) (pow_nonneg hB3 3)) (sub_nonneg.2 hQ1), mul_nonneg ((mul_pos (pow_pos s2 3) (pow_pos s3 3)).le) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s2 4).le) (hB2)) ((s6).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s2 4).le) (hB2)) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB3 5)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 4)) (hB6)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB2)) (pow_nonneg hB3 3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos s2 4)).le) (hB2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (pow_nonneg hB3 3)) hq2, mul_nonneg (mul_nonneg ((pow_pos s2 4).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos s2 4)).le) (hB2)) hq2, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB3 4)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos s2 3).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos s2 6).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB3 4)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (pow_nonneg hB3 4)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos ha0 4).le) (pow_nonneg hB2 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 4) (hA)).le) (hB2)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s2 3)).le) hq4, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (pow_nonneg hB3 3)) hq4, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (pow_nonneg hB2 2)) (hB6)) hq4, mul_nonneg (mul_nonneg ((mul_pos (pow_pos ha0 3) (s3)).le) (hB6)) hq4, mul_nonneg ((pow_pos ha0 4).le) hq5, h3, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p6^2)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p3 * p6)) h3, congrArg (HMul.hMul (p3^2)) h3, congrArg (HMul.hMul (p3^2 * p6)) h3, congrArg (HMul.hMul (p3^3)) h3, congrArg (HMul.hMul (p3^4)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p6)) h3, congrArg (HMul.hMul (p2 * p6^2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2 * p3 * p6)) h3, congrArg (HMul.hMul (p2 * p3^2)) h3, congrArg (HMul.hMul (p2 * p3^2 * p6)) h3, congrArg (HMul.hMul (p2 * p3^3)) h3, congrArg (HMul.hMul (p2 * p3^4)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (p2^2 * p6)) h3, congrArg (HMul.hMul (p2^2 * p3)) h3, congrArg (HMul.hMul (p2^2 * p3 * p6)) h3, congrArg (HMul.hMul (p2^2 * p3^2)) h3, congrArg (HMul.hMul (p2^2 * p3^3)) h3, congrArg (HMul.hMul (p2^3)) h3, congrArg (HMul.hMul (p2^3 * p6)) h3, congrArg (HMul.hMul (p2^3 * p3)) h3, congrArg (HMul.hMul (p2^4)) h3, congrArg (HMul.hMul (p2^4 * p6)) h3, congrArg (HMul.hMul (p2^4 * p3)) h3, congrArg (HMul.hMul (a * p6)) h3, congrArg (HMul.hMul (a * p6^2)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a * p3 * p6)) h3, congrArg (HMul.hMul (a * p3^2)) h3, congrArg (HMul.hMul (a * p3^2 * p6)) h3, congrArg (HMul.hMul (a * p3^3)) h3, congrArg (HMul.hMul (a * p3^4)) h3, congrArg (HMul.hMul (a * p2)) h3, congrArg (HMul.hMul (a * p2 * p6)) h3, congrArg (HMul.hMul (a * p2 * p3 * p6)) h3, congrArg (HMul.hMul (a * p2 * p3^2)) h3, congrArg (HMul.hMul (a * p2 * p3^3)) h3, congrArg (HMul.hMul (a * p2^2)) h3, congrArg (HMul.hMul (a * p2^2 * p6)) h3, congrArg (HMul.hMul (a * p2^2 * p3)) h3, congrArg (HMul.hMul (a * p2^2 * p3 * p6)) h3, congrArg (HMul.hMul (a * p2^2 * p3^2)) h3, congrArg (HMul.hMul (a * p2^3)) h3, congrArg (HMul.hMul (a * p2^3 * p6)) h3, congrArg (HMul.hMul (a * p2^3 * p3)) h3, congrArg (HMul.hMul (a * p2^4)) h3, congrArg (HMul.hMul (a^2)) h3, congrArg (HMul.hMul (a^2 * p6)) h3, congrArg (HMul.hMul (a^2 * p6^2)) h3, congrArg (HMul.hMul (a^2 * p3)) h3, congrArg (HMul.hMul (a^2 * p3 * p6)) h3, congrArg (HMul.hMul (a^2 * p3^2)) h3, congrArg (HMul.hMul (a^2 * p2)) h3, congrArg (HMul.hMul (a^2 * p2 * p6)) h3, congrArg (HMul.hMul (a^2 * p2 * p3)) h3, congrArg (HMul.hMul (a^2 * p2 * p3 * p6)) h3, congrArg (HMul.hMul (a^2 * p2 * p3^2)) h3, congrArg (HMul.hMul (a^2 * p2^2)) h3, congrArg (HMul.hMul (a^2 * p2^2 * p6)) h3, congrArg (HMul.hMul (a^2 * p2^2 * p3)) h3, congrArg (HMul.hMul (a^2 * p2^3)) h3, congrArg (HMul.hMul (a^3)) h3, congrArg (HMul.hMul (a^3 * p3)) h3, congrArg (HMul.hMul (a^3 * p2)) h3, congrArg (HMul.hMul (a^3 * p2 * p6)) h3, congrArg (HMul.hMul (a^3 * p2 * p3)) h3, congrArg (HMul.hMul (a^3 * p2^2)) h3, congrArg (HMul.hMul (a^4)) h3, congrArg (HMul.hMul (a^4 * p2)) h3, h6, congrArg (HMul.hMul (p6)) h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p3 * p6)) h6, congrArg (HMul.hMul (p3^2)) h6, congrArg (HMul.hMul (p3^3)) h6, congrArg (HMul.hMul (p2)) h6, congrArg (HMul.hMul (p2 * p6)) h6, congrArg (HMul.hMul (p2 * p3)) h6, congrArg (HMul.hMul (p2 * p3 * p6)) h6, congrArg (HMul.hMul (p2 * p3^2)) h6, congrArg (HMul.hMul (p2^2)) h6, congrArg (HMul.hMul (p2^2 * p6)) h6, congrArg (HMul.hMul (p2^2 * p3)) h6, congrArg (HMul.hMul (p2^3)) h6, congrArg (HMul.hMul (a)) h6, congrArg (HMul.hMul (a * p6)) h6, congrArg (HMul.hMul (a * p3)) h6, congrArg (HMul.hMul (a * p3 * p6)) h6, congrArg (HMul.hMul (a * p3^2)) h6, congrArg (HMul.hMul (a * p2)) h6, congrArg (HMul.hMul (a * p2 * p6)) h6, congrArg (HMul.hMul (a * p2 * p3)) h6, congrArg (HMul.hMul (a * p2^2)) h6, congrArg (HMul.hMul (a^2)) h6, congrArg (HMul.hMul (a^2 * p6)) h6, congrArg (HMul.hMul (a^2 * p3)) h6, congrArg (HMul.hMul (a^2 * p2)) h6, congrArg (HMul.hMul (a^3)) h6, h7, congrArg (HMul.hMul (p6)) h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p3 * p6)) h7, congrArg (HMul.hMul (p3^2)) h7, congrArg (HMul.hMul (p3^3)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (p2 * p6)) h7, congrArg (HMul.hMul (p2 * p3)) h7, congrArg (HMul.hMul (p2 * p3^2)) h7, congrArg (HMul.hMul (p2^2)) h7, congrArg (HMul.hMul (p2^2 * p6)) h7, congrArg (HMul.hMul (p2^2 * p3)) h7, congrArg (HMul.hMul (p2^3)) h7, congrArg (HMul.hMul (a)) h7, congrArg (HMul.hMul (a * p6)) h7, congrArg (HMul.hMul (a * p3)) h7, congrArg (HMul.hMul (a * p3 * p6)) h7, congrArg (HMul.hMul (a * p3^2)) h7, congrArg (HMul.hMul (a * p2)) h7, congrArg (HMul.hMul (a * p2 * p6)) h7, congrArg (HMul.hMul (a * p2 * p3)) h7, congrArg (HMul.hMul (a * p2^2)) h7, congrArg (HMul.hMul (a^2)) h7, congrArg (HMul.hMul (a^2 * p6)) h7, congrArg (HMul.hMul (a^2 * p3)) h7, congrArg (HMul.hMul (a^2 * p2)) h7, congrArg (HMul.hMul (a^3)) h7, h8, congrArg (HMul.hMul (p6)) h8, congrArg (HMul.hMul (p3)) h8, congrArg (HMul.hMul (p3 * p6)) h8, congrArg (HMul.hMul (p3^2)) h8, congrArg (HMul.hMul (p3^3)) h8, congrArg (HMul.hMul (p2 * p6)) h8, congrArg (HMul.hMul (p2 * p3)) h8, congrArg (HMul.hMul (p2 * p3^2)) h8, congrArg (HMul.hMul (p2^2)) h8, congrArg (HMul.hMul (p2^2 * p3)) h8, congrArg (HMul.hMul (p2^3)) h8, congrArg (HMul.hMul (a)) h8, congrArg (HMul.hMul (a * p6)) h8, congrArg (HMul.hMul (a * p3)) h8, congrArg (HMul.hMul (a * p3^2)) h8, congrArg (HMul.hMul (a * p2)) h8, congrArg (HMul.hMul (a * p2 * p6)) h8, congrArg (HMul.hMul (a * p2 * p3)) h8, congrArg (HMul.hMul (a * p2^2)) h8, congrArg (HMul.hMul (a^2)) h8, congrArg (HMul.hMul (a^2 * p6)) h8, congrArg (HMul.hMul (a^2 * p3)) h8, congrArg (HMul.hMul (a^2 * p2)) h8, congrArg (HMul.hMul (a^3)) h8] -- N:2_3_6_8_1_154

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z4 z5 z6 w2 w3 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_7_1_0_155
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_7_2_0_156
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 + a * p2 := by linear_combination h3 -- N:2_3_7_3_0_157
        linarith [s3, mul_nonneg ((s2).le) hq1, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 - a + 2 * a * p3 + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_3_7_4_0_158
          linarith [mul_pos (hA) (s3), mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p3 - a + 2 * a * p3 + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p2 - a + p2 * p3 + p2^2 + a * p3 + a^2 - a * p2^2 - 2 * a^2 * p3 - a^2 * p2 + a^3 * p2 := by linear_combination h5 -- N:2_3_7_5_0_159
            linarith [mul_nonneg (hB2) (hB3), pow_pos ha0 2, mul_nonneg ((hA).le) hq3, hq5, h2, congrArg (HMul.hMul (p3)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a * p2)) h2]
          · obtain rfl : q5 = 1 - p2 - a + p2 * p3 + p2^2 + a * p3 + a^2 - a * p2^2 - 2 * a^2 * p3 - a^2 * p2 + a^3 * p2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [pow_pos hA 3, mul_pos (mul_pos (ha0) (hA)) (s3), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s3), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((s3).le) hq3, mul_nonneg ((mul_pos (hA) (s2)).le) hq3, h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p3)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, h6] -- N:2_3_7_6_0_160
            · rcases r7 with h7 | h7
              · linarith [mul_pos (mul_pos (hA) (s2)) (s3), mul_pos (pow_pos hA 2) (s7), mul_pos (pow_pos hA 2) (s3), pow_pos hA 3, mul_pos (ha0) (pow_pos s3 2), mul_pos (mul_pos (ha0) (hA)) (s7), mul_pos (mul_pos (ha0) (hA)) (s3), mul_pos (pow_pos ha0 2) (s7), mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg ((mul_pos (hA) (s3)).le) hq3, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((ha0).le) (hB2)) hq4, h2, congrArg (HMul.hMul (p3)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2 * p3)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2^2)) h2, h7] -- N:2_3_7_7_0_161
              · linarith [mul_nonneg ((hA).le) (pow_nonneg hB2 3), mul_pos (mul_pos (hA) (s2)) (pow_pos s7 2), mul_pos (pow_pos hA 2) (pow_pos s7 2), mul_pos (pow_pos hA 2) (pow_pos s3 2), mul_pos (pow_pos hA 3) (s3), mul_pos (mul_pos (ha0) (hA)) (pow_pos s7 2), mul_pos (pow_pos ha0 2) (pow_pos s7 2), mul_pos (pow_pos ha0 2) (pow_pos hA 2), mul_nonneg (mul_nonneg (mul_nonneg (hB2) ((s3).le)) (pow_nonneg hB7 2)) hq1, mul_nonneg (mul_nonneg (hB2) ((pow_pos s3 3).le)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((pow_pos s3 2).le)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 3) ((s3).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (hA) (s3)).le) (pow_nonneg hB7 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((pow_pos s3 2).le)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) ((s3).le)) hq1, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 3)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) (pow_nonneg hB7 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (hB7)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) (hB7)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (hB2) ((s3).le)) ((pow_pos s7 2).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (hB2) ((s7).le)) hq3, mul_nonneg ((mul_pos (hA) (pow_pos s7 2)).le) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) (hB3)) hq3, mul_nonneg ((mul_pos (ha0) (s7)).le) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB3)) ((s7).le)) hq3, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB3 2)) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB3)) ((s7).le)) hq3, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (pow_nonneg hB3 2)) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB3)) ((s7).le)) hq3, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB2)) (hB3)) hq3, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((s3).le)) (hB7)) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((pow_pos s3 2).le)) (sub_nonneg.2 hQ3), mul_nonneg (pow_nonneg hB2 2) (sub_nonneg.2 hQ4), mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB3 2)) (sub_nonneg.2 hQ4), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB3 2)) (sub_nonneg.2 hQ4), h2, congrArg (HMul.hMul (p7)) h2, congrArg (HMul.hMul (p3)) h2, congrArg (HMul.hMul (p3 * p7^2)) h2, congrArg (HMul.hMul (p3^2)) h2, congrArg (HMul.hMul (p3^2 * p7)) h2, congrArg (HMul.hMul (p3^3)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2 * p7)) h2, congrArg (HMul.hMul (p2 * p3)) h2, congrArg (HMul.hMul (p2 * p3^2)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (p2^2 * p7)) h2, congrArg (HMul.hMul (p2^2 * p3)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p3)) h2, congrArg (HMul.hMul (a * p3 * p7)) h2, congrArg (HMul.hMul (a * p3^2)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2 * p3)) h2, congrArg (HMul.hMul (a * p2 * p3 * p7)) h2, congrArg (HMul.hMul (a * p2 * p3^2)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a * p2^2 * p7)) h2, congrArg (HMul.hMul (a * p2^2 * p3)) h2, congrArg (HMul.hMul (a^2)) h2, congrArg (HMul.hMul (a^2 * p3)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, congrArg (HMul.hMul (a^2 * p2 * p7)) h2, congrArg (HMul.hMul (a^2 * p2 * p3)) h2, congrArg (HMul.hMul (a^2 * p2^2)) h2, congrArg (HMul.hMul (a^3 * p2)) h2, h6, congrArg (HMul.hMul (p7)) h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p2)) h6, congrArg (HMul.hMul (a)) h6, congrArg (HMul.hMul (p7)) h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (a)) h7] -- N:2_3_7_7_1_162

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z6 z7 w2 w4 w5
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_5_1_0_163
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_4_5_2_0_164
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_4_5_3_0_165
        linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s4), mul_pos (ha0) (s4), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, h4] -- N:2_4_5_4_0_166
        · rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s5), mul_pos (hA) (s4), mul_pos (ha0) (s5), mul_nonneg ((s2).le) hq3, h5] -- N:2_4_5_5_0_167
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p5 - p4 + p2 * p4 + a * p5 + a * p4 - a^2 * p4 := by linear_combination h6 -- N:2_4_5_6_0_168
              linarith [mul_pos (hA) (s5), mul_nonneg ((s4).le) hq2, hq6]
            · obtain rfl : q6 = 1 - p5 - p4 + p2 * p4 + a * p5 + a * p4 - a^2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos hA 2) (s5), mul_pos (mul_pos (ha0) (s2)) (s4), mul_pos (ha0) (pow_pos s2 2), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (mul_pos (ha0) (hA)) (s2), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s5), mul_pos (pow_pos ha0 2) (hA), mul_nonneg (pow_nonneg hB2 3) hq1, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB5 2)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg ((pow_pos s5 2).le) hq2, mul_nonneg (mul_nonneg (hB4) ((s5).le)) hq2, mul_nonneg (mul_nonneg (hB2) ((s5).le)) hq2, mul_nonneg (mul_nonneg (hB2) (hB4)) hq2, mul_nonneg (mul_nonneg ((mul_pos (hA) (s5)).le) (hB5)) hq2, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s5)).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s4)).le) hq2, mul_nonneg ((pow_pos hA 3).le) hq2, mul_nonneg (mul_nonneg ((ha0).le) (hB4)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB4)) ((s5).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) (hB4)) hq2, mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB4)) hq2, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB5 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s4)).le) (hB5)) (sub_nonneg.2 hQ2), mul_nonneg (pow_nonneg hB2 2) hq3, mul_nonneg ((pow_pos s2 2).le) hq3, mul_nonneg (mul_nonneg (hB4) ((s5).le)) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg (hB2) ((s5).le)) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((hA).le) (hB2)) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (hA) (s5)).le) (sub_nonneg.2 hQ6), mul_nonneg (mul_nonneg ((hA).le) (hB2)) (sub_nonneg.2 hQ6), mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ6), h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h7, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (a)) h7] -- N:2_4_5_7_0_169
              · rcases r8 with h8 | h8
                · linarith [mul_pos (pow_pos s2 2) (s4), mul_nonneg ((hA).le) (pow_nonneg hB4 2), mul_pos (hA) (pow_pos s2 2), mul_pos (mul_pos (ha0) (s2)) (s5), mul_pos (ha0) (pow_pos s2 2), mul_pos (mul_pos (ha0) (hA)) (s5), mul_pos (mul_pos (ha0) (hA)) (s2), mul_pos (pow_pos ha0 2) (s2), mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((s5).le)) hq1, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB5 2)) hq1, mul_nonneg (mul_nonneg ((pow_pos s2 2).le) (hB2)) hq1, mul_nonneg ((mul_pos (ha0) (pow_pos s5 2)).le) hq1, mul_nonneg ((pow_pos ha0 3).le) hq1, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((s2).le) (hB4)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB4)) (hB5)) hq2, mul_nonneg ((mul_pos (hA) (s5)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (hA) (s5)).le) (hB5)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((s5).le)) hq2, mul_nonneg ((mul_pos (hA) (pow_pos s2 2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s4)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB4)) ((s5).le)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (ha0) (s2)) (s5)).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (ha0) (hA)).le) (hB4)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos ha0 3).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((s2).le) (hB4)) hq3, mul_nonneg (mul_nonneg ((s4).le) (hB5)) (sub_nonneg.2 hQ3), mul_nonneg (mul_nonneg ((s2).le) (hB5)) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (s2) (s4)).le) hq6, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h7, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (a)) h7, h8, congrArg (HMul.hMul (p5)) h8, congrArg (HMul.hMul (p4)) h8, congrArg (HMul.hMul (a)) h8] -- N:2_4_5_8_0_170
                · linarith [mul_pos (mul_pos (pow_pos hA 2) (pow_pos s4 4)) (s5), mul_pos (mul_pos (pow_pos hA 3) (pow_pos s4 3)) (s5), mul_pos (mul_pos (pow_pos hA 4) (pow_pos s4 2)) (s5), mul_pos (mul_pos (pow_pos hA 5) (s2)) (s5), mul_pos (pow_pos hA 6) (s4), pow_pos hA 7, mul_pos (ha0) (pow_pos hA 6), mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos s4 3).le) (hB4)) (pow_nonneg hB5 3)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos s4 4) (pow_pos s5 2)).le) (hB5)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 6) (hB4)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (s2) (pow_pos s4 4)).le) (hB4)) (hB5)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos s2 2) (pow_pos s4 4)).le) (hB4)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (pow_pos s4 4)).le) (hB4)) ((s5).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (hA) (pow_pos s4 4)).le) (pow_nonneg hB4 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((s4).le)) ((pow_pos s5 4).le)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 5)) ((s5).le)) hq1, mul_nonneg (mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (pow_pos s4 4)).le) (hB4)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s4 3)).le) (hB4)) (hB5)) hq1, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s4 3)).le) (pow_nonneg hB4 2)) hq1, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (pow_nonneg hB2 5)) hq1, mul_nonneg (mul_nonneg ((mul_pos (s2) (pow_pos s4 5)).le) (hB5)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (s2) (pow_pos s4 5)).le) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (hB2) ((pow_pos s5 5).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (hB2) (hB4)) ((pow_pos s5 4).le)) hq2, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((pow_pos s5 4).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 2) (hB4)) ((pow_pos s5 3).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((s4).le)) (hB4)) ((pow_pos s5 3).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((pow_pos s4 3).le)) ((pow_pos s5 2).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 3) (hB4)) ((pow_pos s5 2).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 3) (hB4)) ((pow_pos s5 2).le)) (hB5)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 3) ((pow_pos s4 2).le)) (hB4)) ((s5).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hB2 4) (hB4)) ((s5).le)) hq2, mul_nonneg ((mul_pos (s2) (pow_pos s4 6)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) (hB4)) ((pow_pos s5 3).le)) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s4 4)).le) (hB5)) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos hA 2) (s2)) (pow_pos s4 4)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos hA 3).le) (pow_nonneg hB2 3)) (hB4)) hq2, mul_nonneg ((mul_pos (mul_pos (pow_pos hA 3) (s2)) (pow_pos s4 3)).le) hq2, mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 4) (pow_pos s4 2)).le) (hB5)) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 5).le) (pow_nonneg hB5 2)) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 5).le) (pow_nonneg hB2 2)) hq2, mul_nonneg ((mul_pos (pow_pos hA 5) (pow_pos s2 2)).le) hq2, mul_nonneg (mul_nonneg ((pow_pos hA 6).le) (hB5)) hq2, mul_nonneg ((mul_pos (pow_pos hA 6) (s4)).le) hq2, mul_nonneg ((mul_pos (ha0) (pow_pos s5 5)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) ((pow_pos s5 4).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB2)) (hB4)) ((pow_pos s5 4).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) ((pow_pos s5 4).le)) hq2, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (pow_pos s5 5)).le) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) (pow_nonneg hB2 3)) ((s4).le)) hq2, mul_nonneg (mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB2)) ((pow_pos s5 4).le)) hq2, mul_nonneg (mul_nonneg ((mul_pos (s2) (pow_pos s4 5)).le) (hB4)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (hA) (pow_pos s4 4)).le) (hB4)) (hB5)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (hA) (pow_pos s4 4)).le) (pow_nonneg hB4 2)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg (mul_nonneg ((mul_pos (pow_pos hA 2) (pow_pos s4 3)).le) (hB4)) (hB5)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (s2) (pow_pos s4 5)).le) (sub_nonneg.2 hQ6), mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 4)) ((s5).le)) (sub_nonneg.2 hQ6), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 5)) (sub_nonneg.2 hQ6), mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (pow_pos s4 4)).le) (sub_nonneg.2 hQ6), h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p5^2)) h4, congrArg (HMul.hMul (p5^3)) h4, congrArg (HMul.hMul (p5^4)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p4 * p5)) h4, congrArg (HMul.hMul (p4 * p5^2)) h4, congrArg (HMul.hMul (p4 * p5^3)) h4, congrArg (HMul.hMul (p4 * p5^4)) h4, congrArg (HMul.hMul (p4^2)) h4, congrArg (HMul.hMul (p4^2 * p5)) h4, congrArg (HMul.hMul (p4^2 * p5^2)) h4, congrArg (HMul.hMul (p4^2 * p5^3)) h4, congrArg (HMul.hMul (p4^3)) h4, congrArg (HMul.hMul (p4^3 * p5)) h4, congrArg (HMul.hMul (p4^3 * p5^2)) h4, congrArg (HMul.hMul (p4^4)) h4, congrArg (HMul.hMul (p4^4 * p5)) h4, congrArg (HMul.hMul (p4^5)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p5^3)) h4, congrArg (HMul.hMul (p2 * p5^4)) h4, congrArg (HMul.hMul (p2 * p4 * p5)) h4, congrArg (HMul.hMul (p2 * p4 * p5^2)) h4, congrArg (HMul.hMul (p2 * p4 * p5^3)) h4, congrArg (HMul.hMul (p2 * p4^2)) h4, congrArg (HMul.hMul (p2 * p4^2 * p5^2)) h4, congrArg (HMul.hMul (p2 * p4^3)) h4, congrArg (HMul.hMul (p2 * p4^3 * p5)) h4, congrArg (HMul.hMul (p2 * p4^4)) h4, congrArg (HMul.hMul (p2^2)) h4, congrArg (HMul.hMul (p2^2 * p5)) h4, congrArg (HMul.hMul (p2^2 * p5^2)) h4, congrArg (HMul.hMul (p2^2 * p5^3)) h4, congrArg (HMul.hMul (p2^2 * p4)) h4, congrArg (HMul.hMul (p2^2 * p4 * p5)) h4, congrArg (HMul.hMul (p2^2 * p4 * p5^2)) h4, congrArg (HMul.hMul (p2^2 * p4^2)) h4, congrArg (HMul.hMul (p2^2 * p4^2 * p5)) h4, congrArg (HMul.hMul (p2^2 * p4^3)) h4, congrArg (HMul.hMul (p2^3)) h4, congrArg (HMul.hMul (p2^3 * p5)) h4, congrArg (HMul.hMul (p2^3 * p5^2)) h4, congrArg (HMul.hMul (p2^3 * p4)) h4, congrArg (HMul.hMul (p2^3 * p4 * p5)) h4, congrArg (HMul.hMul (p2^3 * p4^2)) h4, congrArg (HMul.hMul (p2^4)) h4, congrArg (HMul.hMul (p2^4 * p5)) h4, congrArg (HMul.hMul (p2^4 * p4)) h4, congrArg (HMul.hMul (a)) h4, congrArg (HMul.hMul (a * p5)) h4, congrArg (HMul.hMul (a * p5^3)) h4, congrArg (HMul.hMul (a * p5^4)) h4, congrArg (HMul.hMul (a * p4)) h4, congrArg (HMul.hMul (a * p4 * p5^3)) h4, congrArg (HMul.hMul (a * p4^2)) h4, congrArg (HMul.hMul (a * p4^2 * p5)) h4, congrArg (HMul.hMul (a * p4^2 * p5^2)) h4, congrArg (HMul.hMul (a * p4^3)) h4, congrArg (HMul.hMul (a * p4^3 * p5)) h4, congrArg (HMul.hMul (a * p4^4)) h4, congrArg (HMul.hMul (a * p2)) h4, congrArg (HMul.hMul (a * p2 * p5)) h4, congrArg (HMul.hMul (a * p2 * p5^3)) h4, congrArg (HMul.hMul (a * p2 * p4 * p5^2)) h4, congrArg (HMul.hMul (a * p2 * p4^2)) h4, congrArg (HMul.hMul (a * p2 * p4^2 * p5)) h4, congrArg (HMul.hMul (a * p2 * p4^3)) h4, congrArg (HMul.hMul (a * p2^2)) h4, congrArg (HMul.hMul (a * p2^2 * p5^2)) h4, congrArg (HMul.hMul (a * p2^2 * p4)) h4, congrArg (HMul.hMul (a * p2^2 * p4^2)) h4, congrArg (HMul.hMul (a * p2^3)) h4, congrArg (HMul.hMul (a * p2^3 * p5)) h4, congrArg (HMul.hMul (a * p2^3 * p4)) h4, congrArg (HMul.hMul (a * p2^4)) h4, congrArg (HMul.hMul (a^2)) h4, congrArg (HMul.hMul (a^2 * p5)) h4, congrArg (HMul.hMul (a^2 * p5^2)) h4, congrArg (HMul.hMul (a^2 * p5^3)) h4, congrArg (HMul.hMul (a^2 * p4 * p5^2)) h4, congrArg (HMul.hMul (a^2 * p4^2)) h4, congrArg (HMul.hMul (a^2 * p4^2 * p5)) h4, congrArg (HMul.hMul (a^2 * p4^3)) h4, congrArg (HMul.hMul (a^2 * p2)) h4, congrArg (HMul.hMul (a^2 * p2 * p5)) h4, congrArg (HMul.hMul (a^2 * p2 * p5^2)) h4, congrArg (HMul.hMul (a^2 * p2 * p4)) h4, congrArg (HMul.hMul (a^2 * p2 * p4 * p5)) h4, congrArg (HMul.hMul (a^2 * p2 * p4^2)) h4, congrArg (HMul.hMul (a^2 * p2^3)) h4, congrArg (HMul.hMul (a^3)) h4, congrArg (HMul.hMul (a^3 * p5^2)) h4, congrArg (HMul.hMul (a^3 * p4)) h4, congrArg (HMul.hMul (a^3 * p4 * p5)) h4, congrArg (HMul.hMul (a^3 * p4^2)) h4, congrArg (HMul.hMul (a^3 * p2)) h4, congrArg (HMul.hMul (a^3 * p2 * p5)) h4, congrArg (HMul.hMul (a^3 * p2 * p4)) h4, congrArg (HMul.hMul (a^3 * p2^2)) h4, congrArg (HMul.hMul (a^4)) h4, congrArg (HMul.hMul (a^4 * p5)) h4, congrArg (HMul.hMul (a^4 * p4)) h4, congrArg (HMul.hMul (a^4 * p2)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p5^2)) h5, congrArg (HMul.hMul (p5^3)) h5, congrArg (HMul.hMul (p5^4)) h5, congrArg (HMul.hMul (p4 * p5)) h5, congrArg (HMul.hMul (p4 * p5^2)) h5, congrArg (HMul.hMul (p4 * p5^3)) h5, congrArg (HMul.hMul (p4^2)) h5, congrArg (HMul.hMul (p4^2 * p5)) h5, congrArg (HMul.hMul (p4^2 * p5^2)) h5, congrArg (HMul.hMul (p4^2 * p5^3)) h5, congrArg (HMul.hMul (p4^3)) h5, congrArg (HMul.hMul (p4^3 * p5)) h5, congrArg (HMul.hMul (p4^3 * p5^2)) h5, congrArg (HMul.hMul (p4^4)) h5, congrArg (HMul.hMul (p4^4 * p5)) h5, congrArg (HMul.hMul (p4^5)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p2 * p5^2)) h5, congrArg (HMul.hMul (p2 * p5^3)) h5, congrArg (HMul.hMul (p2 * p5^4)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p2 * p4 * p5)) h5, congrArg (HMul.hMul (p2 * p4 * p5^2)) h5, congrArg (HMul.hMul (p2 * p4 * p5^3)) h5, congrArg (HMul.hMul (p2 * p4^2)) h5, congrArg (HMul.hMul (p2 * p4^2 * p5)) h5, congrArg (HMul.hMul (p2 * p4^2 * p5^2)) h5, congrArg (HMul.hMul (p2 * p4^3)) h5, congrArg (HMul.hMul (p2 * p4^3 * p5)) h5, congrArg (HMul.hMul (p2 * p4^4)) h5, congrArg (HMul.hMul (p2^2)) h5, congrArg (HMul.hMul (p2^2 * p5)) h5, congrArg (HMul.hMul (p2^2 * p5^2)) h5, congrArg (HMul.hMul (p2^2 * p4)) h5, congrArg (HMul.hMul (p2^2 * p4 * p5)) h5, congrArg (HMul.hMul (p2^2 * p4 * p5^2)) h5, congrArg (HMul.hMul (p2^2 * p4^2)) h5, congrArg (HMul.hMul (p2^2 * p4^2 * p5)) h5, congrArg (HMul.hMul (p2^2 * p4^3)) h5, congrArg (HMul.hMul (p2^3)) h5, congrArg (HMul.hMul (p2^3 * p5)) h5, congrArg (HMul.hMul (p2^3 * p4)) h5, congrArg (HMul.hMul (p2^3 * p4 * p5)) h5, congrArg (HMul.hMul (p2^3 * p4^2)) h5, congrArg (HMul.hMul (p2^4)) h5, congrArg (HMul.hMul (p2^4 * p4)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a * p5)) h5, congrArg (HMul.hMul (a * p5^2)) h5, congrArg (HMul.hMul (a * p5^3)) h5, congrArg (HMul.hMul (a * p5^4)) h5, congrArg (HMul.hMul (a * p4)) h5, congrArg (HMul.hMul (a * p4 * p5)) h5, congrArg (HMul.hMul (a * p4 * p5^2)) h5, congrArg (HMul.hMul (a * p4 * p5^3)) h5, congrArg (HMul.hMul (a * p4^2)) h5, congrArg (HMul.hMul (a * p4^2 * p5)) h5, congrArg (HMul.hMul (a * p4^2 * p5^2)) h5, congrArg (HMul.hMul (a * p4^3)) h5, congrArg (HMul.hMul (a * p4^3 * p5)) h5, congrArg (HMul.hMul (a * p4^4)) h5, congrArg (HMul.hMul (a * p2)) h5, congrArg (HMul.hMul (a * p2 * p5)) h5, congrArg (HMul.hMul (a * p2 * p5^2)) h5, congrArg (HMul.hMul (a * p2 * p5^3)) h5, congrArg (HMul.hMul (a * p2 * p4)) h5, congrArg (HMul.hMul (a * p2 * p4 * p5)) h5, congrArg (HMul.hMul (a * p2 * p4 * p5^2)) h5, congrArg (HMul.hMul (a * p2 * p4^2)) h5, congrArg (HMul.hMul (a * p2 * p4^3)) h5, congrArg (HMul.hMul (a * p2^2)) h5, congrArg (HMul.hMul (a * p2^2 * p5)) h5, congrArg (HMul.hMul (a * p2^2 * p5^2)) h5, congrArg (HMul.hMul (a * p2^2 * p4)) h5, congrArg (HMul.hMul (a * p2^2 * p4 * p5)) h5, congrArg (HMul.hMul (a * p2^2 * p4^2)) h5, congrArg (HMul.hMul (a * p2^3 * p4)) h5, congrArg (HMul.hMul (a^2)) h5, congrArg (HMul.hMul (a^2 * p5)) h5, congrArg (HMul.hMul (a^2 * p5^2)) h5, congrArg (HMul.hMul (a^2 * p5^3)) h5, congrArg (HMul.hMul (a^2 * p4)) h5, congrArg (HMul.hMul (a^2 * p4 * p5)) h5, congrArg (HMul.hMul (a^2 * p4^2)) h5, congrArg (HMul.hMul (a^2 * p4^2 * p5)) h5, congrArg (HMul.hMul (a^2 * p4^3)) h5, congrArg (HMul.hMul (a^2 * p2 * p5)) h5, congrArg (HMul.hMul (a^2 * p2 * p4)) h5, congrArg (HMul.hMul (a^2 * p2^2 * p5)) h5, congrArg (HMul.hMul (a^2 * p2^2 * p4)) h5, congrArg (HMul.hMul (a^2 * p2^3)) h5, congrArg (HMul.hMul (a^3)) h5, congrArg (HMul.hMul (a^3 * p5)) h5, congrArg (HMul.hMul (a^3 * p5^2)) h5, congrArg (HMul.hMul (a^3 * p4)) h5, congrArg (HMul.hMul (a^3 * p4 * p5)) h5, congrArg (HMul.hMul (a^3 * p4^2)) h5, congrArg (HMul.hMul (a^3 * p2)) h5, congrArg (HMul.hMul (a^3 * p2^2)) h5, congrArg (HMul.hMul (a^4)) h5, congrArg (HMul.hMul (a^4 * p2)) h5, congrArg (HMul.hMul (a^5)) h5, h7, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p5^2)) h7, congrArg (HMul.hMul (p5^3)) h7, congrArg (HMul.hMul (p5^4)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p4 * p5)) h7, congrArg (HMul.hMul (p4 * p5^2)) h7, congrArg (HMul.hMul (p4 * p5^3)) h7, congrArg (HMul.hMul (p4^2)) h7, congrArg (HMul.hMul (p4^2 * p5)) h7, congrArg (HMul.hMul (p4^2 * p5^2)) h7, congrArg (HMul.hMul (p4^3)) h7, congrArg (HMul.hMul (p4^3 * p5)) h7, congrArg (HMul.hMul (p4^4)) h7, congrArg (HMul.hMul (p4^5)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (p2 * p5)) h7, congrArg (HMul.hMul (p2 * p5^2)) h7, congrArg (HMul.hMul (p2 * p5^3)) h7, congrArg (HMul.hMul (p2 * p5^4)) h7, congrArg (HMul.hMul (p2 * p4)) h7, congrArg (HMul.hMul (p2 * p4 * p5^2)) h7, congrArg (HMul.hMul (p2 * p4 * p5^3)) h7, congrArg (HMul.hMul (p2 * p4^2)) h7, congrArg (HMul.hMul (p2 * p4^2 * p5)) h7, congrArg (HMul.hMul (p2 * p4^2 * p5^2)) h7, congrArg (HMul.hMul (p2 * p4^3)) h7, congrArg (HMul.hMul (p2 * p4^3 * p5)) h7, congrArg (HMul.hMul (p2 * p4^4)) h7, congrArg (HMul.hMul (p2^2)) h7, congrArg (HMul.hMul (p2^2 * p5)) h7, congrArg (HMul.hMul (p2^2 * p5^2)) h7, congrArg (HMul.hMul (p2^2 * p5^3)) h7, congrArg (HMul.hMul (p2^2 * p4)) h7, congrArg (HMul.hMul (p2^2 * p4 * p5)) h7, congrArg (HMul.hMul (p2^2 * p4 * p5^2)) h7, congrArg (HMul.hMul (p2^2 * p4^2)) h7, congrArg (HMul.hMul (p2^2 * p4^2 * p5)) h7, congrArg (HMul.hMul (p2^2 * p4^3)) h7, congrArg (HMul.hMul (p2^3)) h7, congrArg (HMul.hMul (p2^3 * p5)) h7, congrArg (HMul.hMul (p2^3 * p5^2)) h7, congrArg (HMul.hMul (p2^3 * p4)) h7, congrArg (HMul.hMul (p2^3 * p4 * p5)) h7, congrArg (HMul.hMul (p2^3 * p4^2)) h7, congrArg (HMul.hMul (p2^4)) h7, congrArg (HMul.hMul (p2^4 * p5)) h7, congrArg (HMul.hMul (p2^4 * p4)) h7, congrArg (HMul.hMul (p2^5)) h7, congrArg (HMul.hMul (a)) h7, congrArg (HMul.hMul (a * p5)) h7, congrArg (HMul.hMul (a * p5^2)) h7, congrArg (HMul.hMul (a * p5^3)) h7, congrArg (HMul.hMul (a * p5^4)) h7, congrArg (HMul.hMul (a * p4)) h7, congrArg (HMul.hMul (a * p4 * p5)) h7, congrArg (HMul.hMul (a * p4 * p5^2)) h7, congrArg (HMul.hMul (a * p4^2)) h7, congrArg (HMul.hMul (a * p4^2 * p5)) h7, congrArg (HMul.hMul (a * p4^3)) h7, congrArg (HMul.hMul (a * p4^3 * p5)) h7, congrArg (HMul.hMul (a * p4^4)) h7, congrArg (HMul.hMul (a * p2)) h7, congrArg (HMul.hMul (a * p2 * p5^2)) h7, congrArg (HMul.hMul (a * p2 * p5^3)) h7, congrArg (HMul.hMul (a * p2 * p4)) h7, congrArg (HMul.hMul (a * p2 * p4 * p5)) h7, congrArg (HMul.hMul (a * p2 * p4 * p5^2)) h7, congrArg (HMul.hMul (a * p2 * p4^2)) h7, congrArg (HMul.hMul (a * p2 * p4^2 * p5)) h7, congrArg (HMul.hMul (a * p2 * p4^3)) h7, congrArg (HMul.hMul (a * p2^2 * p5^2)) h7, congrArg (HMul.hMul (a * p2^2 * p4 * p5)) h7, congrArg (HMul.hMul (a * p2^2 * p4^2)) h7, congrArg (HMul.hMul (a * p2^3)) h7, congrArg (HMul.hMul (a * p2^3 * p5)) h7, congrArg (HMul.hMul (a * p2^3 * p4)) h7, congrArg (HMul.hMul (a * p2^4)) h7, congrArg (HMul.hMul (a^2)) h7, congrArg (HMul.hMul (a^2 * p5)) h7, congrArg (HMul.hMul (a^2 * p5^2)) h7, congrArg (HMul.hMul (a^2 * p5^3)) h7, congrArg (HMul.hMul (a^2 * p4)) h7, congrArg (HMul.hMul (a^2 * p4 * p5)) h7, congrArg (HMul.hMul (a^2 * p4 * p5^2)) h7, congrArg (HMul.hMul (a^2 * p4^2)) h7, congrArg (HMul.hMul (a^2 * p4^2 * p5)) h7, congrArg (HMul.hMul (a^2 * p4^3)) h7, congrArg (HMul.hMul (a^2 * p2 * p5^2)) h7, congrArg (HMul.hMul (a^2 * p2 * p4)) h7, congrArg (HMul.hMul (a^2 * p2 * p4 * p5)) h7, congrArg (HMul.hMul (a^2 * p2 * p4^2)) h7, congrArg (HMul.hMul (a^2 * p2^2 * p5)) h7, congrArg (HMul.hMul (a^2 * p2^2 * p4)) h7, congrArg (HMul.hMul (a^2 * p2^3)) h7, congrArg (HMul.hMul (a^3)) h7, congrArg (HMul.hMul (a^3 * p5)) h7, congrArg (HMul.hMul (a^3 * p5^2)) h7, congrArg (HMul.hMul (a^3 * p4)) h7, congrArg (HMul.hMul (a^3 * p4 * p5)) h7, congrArg (HMul.hMul (a^3 * p4^2)) h7, congrArg (HMul.hMul (a^3 * p2)) h7, congrArg (HMul.hMul (a^3 * p2 * p5)) h7, congrArg (HMul.hMul (a^3 * p2 * p4)) h7, congrArg (HMul.hMul (a^3 * p2^2)) h7, congrArg (HMul.hMul (a^4)) h7, congrArg (HMul.hMul (a^4 * p5)) h7, congrArg (HMul.hMul (a^4 * p4)) h7, congrArg (HMul.hMul (a^4 * p2)) h7, congrArg (HMul.hMul (a^5)) h7, h8, congrArg (HMul.hMul (p5)) h8, congrArg (HMul.hMul (p5^2)) h8, congrArg (HMul.hMul (p5^3)) h8, congrArg (HMul.hMul (p5^4)) h8, congrArg (HMul.hMul (p4)) h8, congrArg (HMul.hMul (p4 * p5)) h8, congrArg (HMul.hMul (p4 * p5^2)) h8, congrArg (HMul.hMul (p4^2)) h8, congrArg (HMul.hMul (p4^2 * p5)) h8, congrArg (HMul.hMul (p4^2 * p5^2)) h8, congrArg (HMul.hMul (p4^3)) h8, congrArg (HMul.hMul (p4^3 * p5)) h8, congrArg (HMul.hMul (p4^4)) h8, congrArg (HMul.hMul (p4^5)) h8, congrArg (HMul.hMul (p2 * p5)) h8, congrArg (HMul.hMul (p2 * p5^2)) h8, congrArg (HMul.hMul (p2 * p5^3)) h8, congrArg (HMul.hMul (p2 * p4)) h8, congrArg (HMul.hMul (p2 * p4 * p5)) h8, congrArg (HMul.hMul (p2 * p4 * p5^2)) h8, congrArg (HMul.hMul (p2 * p4 * p5^3)) h8, congrArg (HMul.hMul (p2 * p4^2)) h8, congrArg (HMul.hMul (p2 * p4^2 * p5)) h8, congrArg (HMul.hMul (p2 * p4^2 * p5^2)) h8, congrArg (HMul.hMul (p2 * p4^3)) h8, congrArg (HMul.hMul (p2^2)) h8, congrArg (HMul.hMul (p2^2 * p5^2)) h8, congrArg (HMul.hMul (p2^2 * p5^3)) h8, congrArg (HMul.hMul (p2^2 * p4)) h8, congrArg (HMul.hMul (p2^2 * p4 * p5)) h8, congrArg (HMul.hMul (p2^2 * p4^2)) h8, congrArg (HMul.hMul (p2^2 * p4^2 * p5)) h8, congrArg (HMul.hMul (p2^3 * p5)) h8, congrArg (HMul.hMul (p2^3 * p4)) h8, congrArg (HMul.hMul (p2^4)) h8, congrArg (HMul.hMul (a)) h8, congrArg (HMul.hMul (a * p5)) h8, congrArg (HMul.hMul (a * p5^2)) h8, congrArg (HMul.hMul (a * p5^3)) h8, congrArg (HMul.hMul (a * p5^4)) h8, congrArg (HMul.hMul (a * p4)) h8, congrArg (HMul.hMul (a * p4 * p5)) h8, congrArg (HMul.hMul (a * p4 * p5^2)) h8, congrArg (HMul.hMul (a * p4 * p5^3)) h8, congrArg (HMul.hMul (a * p4^2)) h8, congrArg (HMul.hMul (a * p4^2 * p5)) h8, congrArg (HMul.hMul (a * p4^2 * p5^2)) h8, congrArg (HMul.hMul (a * p4^3)) h8, congrArg (HMul.hMul (a * p4^3 * p5)) h8, congrArg (HMul.hMul (a * p4^4)) h8, congrArg (HMul.hMul (a * p2)) h8, congrArg (HMul.hMul (a * p2 * p5)) h8, congrArg (HMul.hMul (a * p2 * p5^2)) h8, congrArg (HMul.hMul (a * p2 * p5^3)) h8, congrArg (HMul.hMul (a * p2 * p4)) h8, congrArg (HMul.hMul (a * p2 * p4 * p5^2)) h8, congrArg (HMul.hMul (a * p2 * p4^2 * p5)) h8, congrArg (HMul.hMul (a * p2 * p4^3)) h8, congrArg (HMul.hMul (a * p2^2 * p5^2)) h8, congrArg (HMul.hMul (a * p2^2 * p4)) h8, congrArg (HMul.hMul (a * p2^2 * p4 * p5)) h8, congrArg (HMul.hMul (a * p2^2 * p4^2)) h8, congrArg (HMul.hMul (a * p2^3)) h8, congrArg (HMul.hMul (a * p2^3 * p5)) h8, congrArg (HMul.hMul (a * p2^3 * p4)) h8, congrArg (HMul.hMul (a * p2^4)) h8, congrArg (HMul.hMul (a^2)) h8, congrArg (HMul.hMul (a^2 * p5)) h8, congrArg (HMul.hMul (a^2 * p5^3)) h8, congrArg (HMul.hMul (a^2 * p4)) h8, congrArg (HMul.hMul (a^2 * p4 * p5)) h8, congrArg (HMul.hMul (a^2 * p4 * p5^2)) h8, congrArg (HMul.hMul (a^2 * p4^2)) h8, congrArg (HMul.hMul (a^2 * p4^2 * p5)) h8, congrArg (HMul.hMul (a^2 * p4^3)) h8, congrArg (HMul.hMul (a^2 * p2)) h8, congrArg (HMul.hMul (a^2 * p2 * p5^2)) h8, congrArg (HMul.hMul (a^2 * p2 * p4)) h8, congrArg (HMul.hMul (a^2 * p2 * p4 * p5)) h8, congrArg (HMul.hMul (a^2 * p2 * p4^2)) h8, congrArg (HMul.hMul (a^2 * p2^2 * p5)) h8, congrArg (HMul.hMul (a^2 * p2^2 * p4)) h8, congrArg (HMul.hMul (a^2 * p2^3)) h8, congrArg (HMul.hMul (a^3)) h8, congrArg (HMul.hMul (a^3 * p5^2)) h8, congrArg (HMul.hMul (a^3 * p4)) h8, congrArg (HMul.hMul (a^3 * p4 * p5)) h8, congrArg (HMul.hMul (a^3 * p4^2)) h8, congrArg (HMul.hMul (a^3 * p2 * p5)) h8, congrArg (HMul.hMul (a^4)) h8, congrArg (HMul.hMul (a^4 * p5)) h8, congrArg (HMul.hMul (a^4 * p4)) h8, congrArg (HMul.hMul (a^4 * p2)) h8, congrArg (HMul.hMul (a^5)) h8] -- N:2_4_5_8_1_171

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z5 z7 w2 w4 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_6_1_0_172
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_4_6_2_0_173
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, h3] -- N:2_4_6_3_0_174
      · linarith [mul_pos (ha0) (s2), mul_pos (ha0) (hA), mul_nonneg ((hA).le) hq2, h3] -- N:2_4_6_3_1_175

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z5 z6 w2 w4 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_7_1_0_176
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_4_7_2_0_177
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 + a * p2 := by linear_combination h3 -- N:2_4_7_3_0_178
        linarith [mul_pos (hA) (s2), hq3]
      · obtain rfl : q3 = 1 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - a + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_4_7_4_0_179
          linarith [s4, mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 - a + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s4), mul_nonneg ((ha0).le) (hB4), mul_pos (ha0) (s2), mul_pos (ha0) (hA), mul_nonneg ((pow_pos hA 2).le) hq3, mul_nonneg ((ha0).le) hq4, h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a * p2)) h2, h5] -- N:2_4_7_5_0_180
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 + p2 * p4 + a * p2 - a * p2^2 + a^2 * p2^2 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos hA 2) (s7), mul_pos (mul_pos (ha0) (s2)) (s4), mul_pos (mul_pos (ha0) (hA)) (s7), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (pow_pos ha0 2) (s7), mul_nonneg ((ha0).le) hq6, congrArg (HMul.hMul (p4)) h2, h7] -- N:2_4_7_7_0_181
              · rcases r8 with h8 | h8
                · linarith [mul_pos (pow_pos hA 2) (s7), mul_pos (mul_pos (ha0) (hA)) (s7), mul_nonneg ((s4).le) hq4, mul_nonneg ((s2).le) hq6, h8] -- N:2_4_7_8_0_182
                · linarith [mul_nonneg ((pow_pos hA 2).le) (hB7), mul_pos (ha0) (pow_pos s4 2), mul_pos (mul_pos (ha0) (hA)) (s7), mul_pos (pow_pos ha0 2) (s7), mul_pos (pow_pos ha0 2) (s4), mul_pos (pow_pos ha0 2) (s2), mul_pos (pow_pos ha0 2) (hA), pow_pos ha0 3, mul_nonneg (pow_nonneg hB2 3) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (hB2)) (sub_nonneg.2 hQ3), mul_nonneg (hB4) hq4, mul_nonneg ((pow_pos s2 2).le) hq4, mul_nonneg ((mul_pos (hA) (s2)).le) hq4, h2, congrArg (HMul.hMul (p4)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2 * p4)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2 * p4)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h7, h8] -- N:2_4_7_8_1_183
            · obtain rfl : q6 = 1 - p2 + p2 * p4 + a * p2 - a * p2^2 + a^2 * p2^2 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (pow_pos hA 2) (s7), mul_pos (mul_pos (ha0) (s2)) (s4), mul_pos (mul_pos (ha0) (hA)) (s7), mul_pos (pow_pos ha0 2) (s7), mul_pos (pow_pos ha0 2) (s4), mul_pos (pow_pos ha0 2) (hA), mul_nonneg ((pow_pos s2 3).le) (sub_nonneg.2 hQ1), congrArg (HMul.hMul (p4)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, congrArg (HMul.hMul (a)) h5, h7] -- N:2_4_7_7_0_184
              · rcases r8 with h8 | h8
                · linarith [pow_pos s2 3, mul_pos (pow_pos hA 2) (s7), mul_pos (mul_pos (ha0) (hA)) (s7), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (pow_pos ha0 2) (s4), mul_nonneg ((s4).le) hq4, mul_nonneg (mul_nonneg ((s2).le) (hB2)) hq4, h2, congrArg (HMul.hMul (p4)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (a * p2)) h2, h5, h8] -- N:2_4_7_8_0_185
                · linarith [mul_nonneg (pow_nonneg hB2 2) ((pow_pos s7 2).le), mul_pos (mul_pos (ha0) (s4)) (pow_pos s7 2), mul_pos (mul_pos (ha0) (hA)) (pow_pos s7 2), mul_pos (pow_pos ha0 2) (pow_pos s7 2), mul_pos (pow_pos ha0 3) (s4), mul_nonneg (mul_nonneg (pow_nonneg hB2 3) (hB4)) hq1, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((pow_pos s7 2).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (pow_nonneg hB2 3) ((s7).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 2)) (hB7)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB2 3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (hA) (s2)).le) (pow_nonneg hB2 2)) hq3, mul_nonneg (mul_nonneg ((s4).le) (hB7)) hq4, mul_nonneg ((pow_pos s4 2).le) hq4, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) ((s7).le)) hq4, mul_nonneg (mul_nonneg (pow_nonneg hB2 2) (hB4)) hq4, mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB2)) ((s4).le)) hq4, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq4, mul_nonneg ((mul_pos (hA) (s7)).le) hq4, mul_nonneg ((mul_pos (hA) (pow_pos s7 2)).le) hq4, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB4)) ((s7).le)) hq4, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB2)) ((s4).le)) hq4, mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB2 2)) hq4, mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (s7)).le) hq4, mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB7 2)) hq4, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s4)).le) (hB7)) hq4, mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s4)).le) hq4, h2, congrArg (HMul.hMul (p7)) h2, congrArg (HMul.hMul (p7^2)) h2, congrArg (HMul.hMul (p4 * p7)) h2, congrArg (HMul.hMul (p4^2)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2 * p7)) h2, congrArg (HMul.hMul (p2 * p7^2)) h2, congrArg (HMul.hMul (p2 * p4)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (p2^2 * p7)) h2, congrArg (HMul.hMul (p2^2 * p4)) h2, congrArg (HMul.hMul (p2^3)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p7)) h2, congrArg (HMul.hMul (a * p4)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2 * p7)) h2, congrArg (HMul.hMul (a * p2 * p7^2)) h2, congrArg (HMul.hMul (a * p2 * p4)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a * p2^2 * p7)) h2, congrArg (HMul.hMul (a * p2^2 * p4)) h2, congrArg (HMul.hMul (a * p2^3)) h2, congrArg (HMul.hMul (a^2)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, congrArg (HMul.hMul (a^2 * p2 * p7)) h2, congrArg (HMul.hMul (a^2 * p2 * p4)) h2, congrArg (HMul.hMul (a^2 * p2^2)) h2, congrArg (HMul.hMul (a^3 * p2)) h2, h5, congrArg (HMul.hMul (p7)) h5, congrArg (HMul.hMul (p7^2)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p7)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p2^2)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a * p7)) h5, congrArg (HMul.hMul (a * p4)) h5, congrArg (HMul.hMul (a * p2)) h5, congrArg (HMul.hMul (a^2)) h5, h7, congrArg (HMul.hMul (p7)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (a)) h7, h8, congrArg (HMul.hMul (p7)) h8, congrArg (HMul.hMul (p4)) h8, congrArg (HMul.hMul (p2)) h8, congrArg (HMul.hMul (a)) h8] -- N:2_4_7_8_1_186

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z4 z7 w2 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_5_6_1_0_187
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_5_6_2_0_188
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, h3] -- N:2_5_6_3_0_189
      · linarith [mul_pos (ha0) (s2), mul_pos (ha0) (hA), mul_nonneg ((hA).le) hq2, h3] -- N:2_5_6_3_1_190

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z4 z6 w2 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_5_7_1_0_191
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_5_7_2_0_192
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 + a * p2 := by linear_combination h3 -- N:2_5_7_3_0_193
        linarith [mul_pos (hA) (s2), hq3]
      · obtain rfl : q3 = 1 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · rcases r5 with h5 | h5
          · obtain rfl : q5 = -p5 - p2 + p2^2 - a * p2^2 := by linear_combination h5 -- N:2_5_7_5_0_194
            linarith [s5, mul_nonneg ((s2).le) hq3, hq5]
          · obtain rfl : q5 = 1 - p5 - p2 + p2^2 - a * p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p5 - a + 2 * a * p5 + a * p2 - a * p2^2 + a^2 * p2^2 := by linear_combination h6 -- N:2_5_7_6_0_195
              linarith [pow_nonneg hB2 2, pow_pos ha0 2, h2, congrArg (HMul.hMul (p2)) h2, h4]
            · obtain rfl : q6 = 1 - p5 - a + 2 * a * p5 + a * p2 - a * p2^2 + a^2 * p2^2 := by linear_combination h6 -- N:2_5_7_6_1_196
              linarith [pow_nonneg hB2 2, pow_pos ha0 2, h2, congrArg (HMul.hMul (p2)) h2, h4]
        · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ3), h4] -- N:2_5_7_4_1_197

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z4 z5 w2 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_6_7_1_0_198
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_6_7_2_0_199
    · rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), h3] -- N:2_6_7_3_0_200
      · linarith [ha0, mul_nonneg (hB2) hq1, h3] -- N:2_6_7_3_1_201

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z6 z7 w3 w4 w5
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_5_1_0_202
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_4_5_2_0_203
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - a + a^2 - a^3 := by linear_combination h3 -- N:3_4_5_3_0_204
        linarith [s3, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - a + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s4), mul_pos (hA) (s3), mul_pos (ha0) (s4), mul_nonneg ((ha0).le) hq3, h4] -- N:3_4_5_4_0_205
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, mul_nonneg ((s3).le) hq2, h5] -- N:3_4_5_5_0_206
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s5), mul_pos (hA) (s4), mul_nonneg ((mul_pos (ha0) (s4)).le) (sub_nonneg.2 hQ1), mul_nonneg ((s3).le) hq3, h6] -- N:3_4_5_6_0_207
            · linarith [mul_pos (hA) (pow_pos s3 2), mul_pos (ha0) (pow_pos s3 2), mul_nonneg ((pow_pos ha0 2).le) hq3, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (a)) h5, h6] -- N:3_4_5_6_1_208

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z5 z7 w3 w4 w6
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_6_1_0_209
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_4_6_2_0_210
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((ha0).le) hq2, h3] -- N:3_4_6_3_0_211
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 + a * p3 := by linear_combination h4 -- N:3_4_6_4_0_212
          linarith [s4, mul_nonneg ((s3).le) hq1, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 + a * p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s4), mul_pos (hA) (s3), mul_pos (ha0) (s3), mul_pos (ha0) (hA), mul_nonneg ((ha0).le) hq4, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ4), h5, congrArg (HMul.hMul (a)) h5] -- N:3_4_6_5_0_213
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s4).le) hq2, h6] -- N:3_4_6_6_0_214
            · rcases r7 with h7 | h7
              · obtain rfl : q7 = -p6 - p3 + p3 * p4 + p3^2 + a * p6 - a * p3^2 := by linear_combination h7 -- N:3_4_6_7_0_215
                linarith [mul_pos (hA) (s6), mul_nonneg ((s3).le) hq4, hq7]
              · obtain rfl : q7 = 1 - p6 - p3 + p3 * p4 + p3^2 + a * p6 - a * p3^2 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (s4) (s6), pow_pos s3 2, mul_pos (ha0) (s4), pow_pos ha0 2, mul_nonneg ((mul_pos (hA) (s6)).le) hq1, mul_nonneg (mul_nonneg ((ha0).le) (hB6)) hq1, mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ1), mul_nonneg ((mul_pos (ha0) (s6)).le) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((s4).le) (hB4)) (sub_nonneg.2 hQ2), mul_nonneg ((s4).le) hq4, mul_nonneg (hB3) hq4, mul_nonneg ((mul_pos (hA) (s4)).le) hq4, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (a)) h5, h6, congrArg (HMul.hMul (p4)) h6, h8] -- N:3_4_6_8_0_216
                · linarith [pow_pos s4 3, mul_pos (ha0) (pow_pos s4 2), mul_nonneg (mul_nonneg ((hA).le) (pow_nonneg hB6 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg (hB3) ((s4).le)) (hB6)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (pow_nonneg hB3 2) ((s4).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((ha0).le) (pow_nonneg hB6 2)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((mul_pos (ha0) (s4)).le) (hB6)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((pow_pos s4 2).le) (hB4)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (pow_pos s3 2) (s4)).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((mul_pos (hA) (s3)).le) (hB6)) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB3)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s4)).le) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (ha0) (pow_pos hA 2)).le) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (hA) (s3)) (s4)).le) hq4, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB6)) hq4, h3, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p4)) h3, congrArg (HMul.hMul (p4 * p6)) h3, congrArg (HMul.hMul (p4^2)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p3 * p6)) h3, congrArg (HMul.hMul (p3 * p4)) h3, congrArg (HMul.hMul (p3^2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p4)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a^2)) h3, h5, congrArg (HMul.hMul (p6)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (p3 * p6)) h5, congrArg (HMul.hMul (p3 * p4)) h5, congrArg (HMul.hMul (p3^2)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a * p6)) h5, congrArg (HMul.hMul (a * p4)) h5, congrArg (HMul.hMul (a * p3)) h5, congrArg (HMul.hMul (a^2)) h5, h6, congrArg (HMul.hMul (p6)) h6, congrArg (HMul.hMul (p4)) h6, congrArg (HMul.hMul (p4^2)) h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p3^2)) h6, congrArg (HMul.hMul (a)) h6, congrArg (HMul.hMul (a * p6)) h6, congrArg (HMul.hMul (a * p4)) h6, congrArg (HMul.hMul (a * p3)) h6, congrArg (HMul.hMul (a^2)) h6, h8, congrArg (HMul.hMul (p6)) h8, congrArg (HMul.hMul (p4)) h8, congrArg (HMul.hMul (p3)) h8, congrArg (HMul.hMul (a)) h8] -- N:3_4_6_8_1_217

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z5 z6 w3 w4 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_7_1_0_218
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_4_7_2_0_219
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_4_7_2_1_220

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z4 z7 w3 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_5_6_1_0_221
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_5_6_2_0_222
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((ha0).le) hq2, h3] -- N:3_5_6_3_0_223
      · rcases r4 with h4 | h4
        · rcases r5 with h5 | h5
          · obtain rfl : q5 = -p5 - p3 + a * p3 - a^2 * p3 := by linear_combination h5 -- N:3_5_6_5_0_224
            linarith [s5, s3, hq5, congrArg (HMul.hMul (a)) h4]
          · obtain rfl : q5 = 1 - p5 - p3 + a * p3 - a^2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s3), h4] -- N:3_5_6_6_0_225
            · rcases r7 with h7 | h7
              · obtain rfl : q7 = -p6 - p5 + a * p6 + a * p5 - a^2 * p5 := by linear_combination h7 -- N:3_5_6_7_0_226
                linarith [mul_pos (hA) (s3), h4]
              · obtain rfl : q7 = 1 - p6 - p5 + a * p6 + a * p5 - a^2 * p5 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (hA) (s3), h4] -- N:3_5_6_8_0_227
                · linarith [mul_pos (hA) (s3), h4] -- N:3_5_6_8_1_228
        · linarith [ha0, mul_nonneg (hB3) hq1, h4] -- N:3_5_6_4_1_229

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z4 z6 w3 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_5_7_1_0_230
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_5_7_2_0_231
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_5_7_2_1_232

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z4 z5 w3 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_6_7_1_0_233
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_6_7_2_0_234
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_6_7_2_1_235

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z3 z7 w4 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_5_6_1_0_236
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:4_5_6_2_0_237
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (a)) h3] -- N:4_5_6_3_0_238
      · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ2), h3] -- N:4_5_6_3_1_239

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z6 w4 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_5_7_1_0_240
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:4_5_7_2_0_241
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:4_5_7_2_1_242

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z5 w4 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_6_7_1_0_243
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:4_6_7_2_0_244
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:4_6_7_2_1_245

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 z4 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:5_6_7_1_0_246
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:5_6_7_2_0_247
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:5_6_7_2_1_248

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_5 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z6 z7 w2 w3 w4 w5
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_5_1_0_249
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_4_5_2_0_250
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3 -- N:2_3_4_5_3_0_251
        linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 - a + 2 * a * p2 + a^2 - a^3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s4), mul_pos (hA) (s3), mul_pos (ha0) (s4), mul_nonneg ((s2).le) hq2, mul_nonneg ((ha0).le) hq3, h4] -- N:2_3_4_5_4_0_252
        · rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s5), mul_pos (hA) (s4), mul_pos (ha0) (s5), mul_nonneg ((s3).le) hq2, mul_nonneg ((s2).le) hq3, h5] -- N:2_3_4_5_5_0_253
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s5), mul_nonneg ((s4).le) hq2, mul_nonneg ((s3).le) hq3, h6] -- N:2_3_4_5_6_0_254
            · linarith [mul_pos (hA) (pow_pos s3 2), mul_nonneg ((mul_pos (hA) (s2)).le) (hB5), mul_pos (ha0) (pow_pos s3 2), mul_pos (mul_pos (ha0) (s2)) (s4), mul_nonneg ((mul_pos (ha0) (pow_pos s2 2)).le) hq1, mul_nonneg (mul_nonneg ((mul_pos (ha0) (s2)).le) (hB4)) hq2, mul_nonneg ((mul_pos (pow_pos ha0 2) (s2)).le) hq2, mul_nonneg ((mul_pos (mul_pos (hA) (s2)) (s4)).le) (sub_nonneg.2 hQ2), mul_nonneg (mul_nonneg ((s2).le) (hB3)) hq3, mul_nonneg ((pow_pos ha0 2).le) hq3, congrArg (HMul.hMul (a)) h4, h5, congrArg (HMul.hMul (a)) h5, h6, congrArg (HMul.hMul (p2)) h6] -- N:2_3_4_5_6_1_255

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z5 z7 w2 w3 w4 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_6_1_0_256
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_4_6_2_0_257
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, h3] -- N:2_3_4_6_3_0_258
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 - p2 + p2^2 + a * p3 + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_3_4_6_4_0_259
          linarith [s4, mul_nonneg ((s3).le) hq1, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 - p2 + p2^2 + a * p3 + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s4), mul_nonneg ((s3).le) hq2, mul_nonneg ((ha0).le) hq4, h5] -- N:2_3_4_6_5_0_260
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s6), mul_pos (ha0) (s6), mul_nonneg ((s4).le) hq2, mul_nonneg ((s2).le) hq4, h6] -- N:2_3_4_6_6_0_261
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA) (s6), mul_nonneg ((s3).le) hq4, h7] -- N:2_3_4_6_7_0_262
              · linarith [mul_nonneg (pow_nonneg hB3 2) (hB4), mul_pos (pow_pos s3 2) (s4), mul_pos (mul_pos (hA) (s3)) (s4), mul_pos (mul_pos (hA) (s2)) (s3), mul_nonneg ((pow_pos hA 2).le) (hB6), mul_pos (ha0) (pow_pos s4 2), mul_pos (mul_pos (ha0) (s2)) (s6), mul_pos (mul_pos (ha0) (s2)) (s4), mul_pos (mul_pos (ha0) (hA)) (s4), mul_pos (mul_pos (ha0) (hA)) (s2), mul_pos (ha0) (pow_pos hA 2), mul_pos (pow_pos ha0 2) (s4), mul_nonneg (mul_nonneg (mul_nonneg ((s2).le) (hB2)) (hB3)) hq1, mul_nonneg (mul_nonneg ((s2).le) (pow_nonneg hB2 2)) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((hA).le) (hB3)) (hB6)) hq1, mul_nonneg (mul_nonneg ((pow_pos hA 2).le) (hB6)) hq1, mul_nonneg ((mul_pos (pow_pos ha0 2) (hA)).le) hq1, mul_nonneg (mul_nonneg (mul_nonneg ((ha0).le) (hB3)) ((s6).le)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((pow_pos ha0 2).le) (hB3)) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg (pow_nonneg hB3 2) (hB4)) hq2, mul_nonneg ((mul_pos (pow_pos s3 2) (s4)).le) hq2, mul_nonneg ((mul_pos (s2) (s4)).le) hq2, mul_nonneg (mul_nonneg ((s2).le) (hB3)) hq2, mul_nonneg ((pow_pos s2 2).le) hq2, mul_nonneg ((pow_pos s2 3).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s4)).le) hq2, mul_nonneg ((mul_pos (pow_pos hA 2) (s2)).le) hq2, mul_nonneg ((pow_pos ha0 3).le) hq2, mul_nonneg (mul_nonneg ((hA).le) (hB6)) (sub_nonneg.2 hQ2), mul_nonneg ((mul_pos (mul_pos (ha0) (hA)) (s3)).le) (sub_nonneg.2 hQ2), mul_nonneg (pow_nonneg hB3 2) hq4, mul_nonneg ((mul_pos (hA) (s4)).le) hq4, mul_nonneg ((mul_pos (hA) (s2)).le) hq4, h3, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p4)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p4)) h3, congrArg (HMul.hMul (a * p3)) h3, congrArg (HMul.hMul (a^2)) h3, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (a)) h5, h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p2)) h6, congrArg (HMul.hMul (a)) h6, h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (a)) h7] -- N:2_3_4_6_7_1_263

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z5 z6 w2 w3 w4 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_7_1_0_264
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_4_7_2_0_265
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 + a * p2 := by linear_combination h3 -- N:2_3_4_7_3_0_266
        linarith [s3, mul_nonneg ((s2).le) hq1, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 - a + 2 * a * p3 + a * p2 - a^2 * p2 := by linear_combination h4 -- N:2_3_4_7_4_0_267
          linarith [s4, mul_nonneg ((s3).le) hq1, mul_nonneg ((ha0).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 - a + 2 * a * p3 + a * p2 - a^2 * p2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s4), mul_nonneg ((s2).le) hq3, mul_nonneg ((ha0).le) hq4, h5] -- N:2_3_4_7_5_0_268
          · rcases r6 with h6 | h6
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA) (s7), mul_pos (ha0) (s7), mul_nonneg ((s4).le) hq3, mul_nonneg ((s3).le) hq4, h7] -- N:2_3_4_7_7_0_269
              · linarith [mul_pos (hA) (pow_pos s3 2), mul_pos (mul_pos (ha0) (s3)) (s4), mul_nonneg (mul_nonneg (hB2) ((s3).le)) hq3, mul_nonneg ((mul_pos (hA) (s3)).le) hq4, mul_nonneg ((mul_pos (hA) (s2)).le) hq4, congrArg (HMul.hMul (p3)) h5, h6, congrArg (HMul.hMul (a)) h6] -- N:2_3_4_7_7_1_270
            · linarith [mul_pos (hA) (s4), mul_pos (ha0) (s4), mul_nonneg (mul_nonneg ((ha0).le) (hB3)) hq3, mul_nonneg ((mul_pos (hA) (s3)).le) (sub_nonneg.2 hQ3), mul_nonneg (hB2) hq4, h6] -- N:2_3_4_7_6_1_271

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z4 z7 w2 w3 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_5_6_1_0_272
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_5_6_2_0_273
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, h3] -- N:2_3_5_6_3_0_274
      · rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s3), mul_nonneg ((s2).le) hq2, h4] -- N:2_3_5_6_4_0_275
        · linarith [pow_pos s2 2, mul_pos (ha0) (s3), mul_pos (ha0) (hA), mul_nonneg (pow_nonneg hB2 2) (sub_nonneg.2 hQ1), mul_nonneg (mul_nonneg ((ha0).le) (hB2)) (sub_nonneg.2 hQ1), mul_nonneg ((mul_pos (ha0) (s3)).le) hq2, mul_nonneg (mul_nonneg ((ha0).le) (hB2)) hq2, mul_nonneg ((mul_pos (ha0) (hA)).le) hq2, mul_nonneg (mul_nonneg ((hA).le) (hB3)) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (a)) h3, h4, congrArg (HMul.hMul (a)) h4] -- N:2_3_5_6_4_1_276

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z4 z6 w2 w3 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_5_7_1_0_277
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_5_7_2_0_278
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 + a * p2 := by linear_combination h3 -- N:2_3_5_7_3_0_279
        linarith [s3, mul_nonneg ((s2).le) hq1, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s3), mul_nonneg ((ha0).le) hq3, h4] -- N:2_3_5_7_4_0_280
        · linarith [mul_pos (hA) (s2), mul_pos (ha0) (s3), mul_nonneg ((hA).le) hq3, h4] -- N:2_3_5_7_4_1_281

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z4 z5 w2 w3 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_6_7_1_0_282
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_6_7_2_0_283
    · rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, h3] -- N:2_3_6_7_3_0_284
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 + a * p3 := by linear_combination h4 -- N:2_3_6_7_4_0_285
          linarith [mul_pos (hA) (s3), hq4]
        · obtain rfl : q4 = 1 - p3 + a * p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -a + a * p3 - a^2 * p3 := by linear_combination h5 -- N:2_3_6_7_5_0_286
            linarith [mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg (pow_nonneg hB2 2) (sub_nonneg.2 hQ1), mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ4), hq5, mul_nonneg ((hA).le) hq5, congrArg (HMul.hMul (p3)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a^2)) h3]
          · obtain rfl : q5 = 1 - a + a * p3 - a^2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s6), mul_pos (ha0) (s6), mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg (mul_nonneg ((hA).le) (hB3)) hq1, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a * p3)) h2, congrArg (HMul.hMul (a * p2)) h2, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a^2)) h3, h6] -- N:2_3_6_7_6_0_287
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA) (s7), mul_pos (hA) (s6), mul_pos (hA) (s2), mul_pos (ha0) (s7), mul_pos (ha0) (s6), mul_pos (ha0) (s3), mul_nonneg (mul_nonneg (hB2) ((s3).le)) (sub_nonneg.2 hQ1), h2, congrArg (HMul.hMul (a * p3)) h2, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (a * p3)) h3, h6, h7] -- N:2_3_6_7_7_0_288
              · rcases r8 with h8 | h8
                · linarith [mul_pos (hA) (s7), mul_pos (hA) (s6), mul_pos (ha0) (s7), mul_nonneg (mul_nonneg (hB2) ((s3).le)) (sub_nonneg.2 hQ1), mul_nonneg ((pow_pos s2 2).le) (sub_nonneg.2 hQ4), congrArg (HMul.hMul (p3^2)) h2, h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (a * p3)) h3, h7, h8] -- N:2_3_6_7_8_0_289
                · linarith [mul_pos (hA) (s6), mul_pos (ha0) (s7), mul_pos (ha0) (s6), pow_pos ha0 2, mul_nonneg ((pow_pos hA 2).le) hq1, mul_nonneg (pow_nonneg hB2 2) (sub_nonneg.2 hQ1), mul_nonneg (pow_nonneg hB2 2) hq4, h2, congrArg (HMul.hMul (p3^2)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p3)) h2, h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (a)) h3, congrArg (HMul.hMul (a * p3)) h3, h6, h7, h8] -- N:2_3_6_7_8_1_290

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z3 z7 w2 w4 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_5_6_1_0_291
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_4_5_6_2_0_292
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), mul_nonneg ((ha0).le) hq2, h3] -- N:2_4_5_6_3_0_293
      · linarith [mul_pos (ha0) (s2), mul_pos (ha0) (hA), mul_nonneg ((hA).le) hq2, h3] -- N:2_4_5_6_3_1_294

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z6 w2 w4 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_5_7_1_0_295
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_4_5_7_2_0_296
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p2 + a * p2 := by linear_combination h3 -- N:2_4_5_7_3_0_297
        linarith [mul_pos (hA) (s2), hq3]
      · obtain rfl : q3 = 1 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((ha0).le) hq3, h4] -- N:2_4_5_7_4_0_298
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, mul_nonneg ((s2).le) hq3, h5] -- N:2_4_5_7_5_0_299
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p5 + a * p5 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s7, mul_nonneg ((s4).le) hq3, mul_nonneg ((ha0).le) hq6, h7] -- N:2_4_5_7_7_0_300
              · linarith [mul_pos (hA) (s5), hq6] -- N:2_4_5_7_7_1_301
            · obtain rfl : q6 = 1 - p5 + a * p5 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s7, mul_nonneg ((s4).le) hq3, mul_nonneg ((ha0).le) hq6, h7] -- N:2_4_5_7_7_0_302
              · rcases r8 with h8 | h8
                · linarith [mul_pos (hA) (s7), mul_pos (ha0) (s5), mul_pos (ha0) (s2), mul_pos (ha0) (hA), pow_pos ha0 2, mul_nonneg (pow_nonneg hB5 2) (sub_nonneg.2 hQ3), mul_nonneg ((mul_pos (s2) (s5)).le) hq6, mul_nonneg ((pow_pos hA 2).le) hq6, mul_nonneg ((mul_pos (ha0) (hA)).le) (sub_nonneg.2 hQ6), h2, congrArg (HMul.hMul (p5)) h2, congrArg (HMul.hMul (a * p5)) h2, h8] -- N:2_4_5_7_8_0_303
                · rcases r9 with h9 | h9
                  · linarith [h9] -- N:2_4_5_7_9_0_304
                  · rcases r10 with h10 | h10
                    · obtain rfl : q10 = -1 - p7 - p4 + a + p4 * p5 + p2 * p7 - a * p4 * p5 - a * p2 * p7 := by linear_combination h10 -- N:2_4_5_7_10_0_305
                      linarith [hA, mul_nonneg ((s7).le) hq3, mul_nonneg ((s4).le) hq6, hq10]
                    · obtain rfl : q10 = -p7 - p4 + a + p4 * p5 + p2 * p7 - a * p4 * p5 - a * p2 * p7 := by linear_combination h10 -- N:2_4_5_7_10_1_306
                      linarith [mul_pos (mul_pos (hA) (s4)) (s5), mul_pos (mul_pos (ha0) (s2)) (s7), mul_nonneg ((mul_pos (ha0) (pow_pos s5 2)).le) (sub_nonneg.2 hQ1), mul_nonneg ((s7).le) hq10, mul_nonneg ((s4).le) hq10, mul_nonneg (mul_nonneg (hB2) ((s5).le)) hq10, mul_nonneg ((mul_pos (s2) (s4)).le) hq10, mul_nonneg (mul_nonneg ((s2).le) (hB2)) hq10, mul_nonneg ((hA).le) hq10, mul_nonneg (mul_nonneg ((hA).le) (hB5)) hq10, mul_nonneg ((mul_pos (hA) (s2)).le) hq10, mul_nonneg ((mul_pos (ha0) (hA)).le) hq10, h2, congrArg (HMul.hMul (p7)) h2, congrArg (HMul.hMul (p7^2)) h2, congrArg (HMul.hMul (p5)) h2, congrArg (HMul.hMul (p5 * p7)) h2, congrArg (HMul.hMul (p5^2)) h2, congrArg (HMul.hMul (p4 * p7)) h2, congrArg (HMul.hMul (p4 * p5)) h2, congrArg (HMul.hMul (p4^2)) h2, congrArg (HMul.hMul (p2)) h2, congrArg (HMul.hMul (p2 * p7)) h2, congrArg (HMul.hMul (p2 * p5)) h2, congrArg (HMul.hMul (p2^2)) h2, congrArg (HMul.hMul (a)) h2, congrArg (HMul.hMul (a * p7)) h2, congrArg (HMul.hMul (a * p5)) h2, congrArg (HMul.hMul (a * p5^2)) h2, congrArg (HMul.hMul (a * p4)) h2, congrArg (HMul.hMul (a * p4 * p5)) h2, congrArg (HMul.hMul (a * p2)) h2, congrArg (HMul.hMul (a * p2 * p7)) h2, congrArg (HMul.hMul (a * p2 * p4)) h2, congrArg (HMul.hMul (a * p2^2)) h2, congrArg (HMul.hMul (a^2 * p5)) h2, congrArg (HMul.hMul (a^2 * p2)) h2, h4, congrArg (HMul.hMul (p7)) h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p5 * p7)) h4, congrArg (HMul.hMul (p5^2)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p4 * p5)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (p2 * p7)) h4, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p4)) h4, congrArg (HMul.hMul (p2^2)) h4, congrArg (HMul.hMul (a)) h4, congrArg (HMul.hMul (a * p7)) h4, congrArg (HMul.hMul (a * p5)) h4, congrArg (HMul.hMul (a * p4)) h4, congrArg (HMul.hMul (a * p2)) h4, congrArg (HMul.hMul (a^2)) h4, congrArg (HMul.hMul (p7)) h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p4 * p7)) h5, congrArg (HMul.hMul (p4 * p5)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p7)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (a)) h5, congrArg (HMul.hMul (a * p7)) h5, congrArg (HMul.hMul (a * p5)) h5, congrArg (HMul.hMul (a * p4)) h5, congrArg (HMul.hMul (a * p2)) h5, congrArg (HMul.hMul (a^2)) h5, h7, congrArg (HMul.hMul (p7)) h7, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p4 * p5)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (p2 * p7)) h7, congrArg (HMul.hMul (p2 * p5)) h7, congrArg (HMul.hMul (p2^2)) h7, congrArg (HMul.hMul (a)) h7, congrArg (HMul.hMul (a * p5)) h7, congrArg (HMul.hMul (a * p2)) h7, congrArg (HMul.hMul (a^2)) h7, h8, congrArg (HMul.hMul (p5)) h8, congrArg (HMul.hMul (p4)) h8, congrArg (HMul.hMul (p4 * p5)) h8, congrArg (HMul.hMul (p4^2)) h8, congrArg (HMul.hMul (p2)) h8, congrArg (HMul.hMul (p2 * p7)) h8, congrArg (HMul.hMul (p2 * p4)) h8, congrArg (HMul.hMul (p2^2)) h8, congrArg (HMul.hMul (a)) h8, congrArg (HMul.hMul (a * p7)) h8, congrArg (HMul.hMul (a * p5)) h8, congrArg (HMul.hMul (a * p4)) h8, congrArg (HMul.hMul (a * p2)) h8, congrArg (HMul.hMul (a^2)) h8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z5 w2 w4 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_6_7_1_0_307
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_4_6_7_2_0_308
    · rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), h3] -- N:2_4_6_7_3_0_309
      · linarith [ha0, mul_nonneg (hB2) hq1, h3] -- N:2_4_6_7_3_1_310

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 z4 w2 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_5_6_7_1_0_311
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_5_6_7_2_0_312
    · rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), h3] -- N:2_5_6_7_3_0_313
      · linarith [ha0, mul_nonneg (hB2) hq1, h3] -- N:2_5_6_7_3_1_314

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z2 z7 w3 w4 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_5_6_1_0_315
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -a + a^2 := by linear_combination h2 -- N:3_4_5_6_2_0_316
      linarith [mul_pos (ha0) (hA), hq2]
    · obtain rfl : q2 = 1 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((ha0).le) hq2, h3] -- N:3_4_5_6_3_0_317
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq1, h4] -- N:3_4_5_6_4_0_318
        · rcases r5 with h5 | h5
          · linarith [s5, s3, mul_nonneg (hB3) hq1, h4, congrArg (HMul.hMul (a)) h4, h5] -- N:3_4_5_6_5_0_319
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s5).le) hq1, mul_nonneg ((s4).le) hq2, h6] -- N:3_4_5_6_6_0_320
            · rcases r7 with h7 | h7
              · obtain rfl : q7 = -p6 - p5 + a * p6 + a * p5 - a^2 * p5 := by linear_combination h7 -- N:3_4_5_6_7_0_321
                linarith [pow_pos s5 2, mul_pos (s4) (s5), mul_pos (hA) (s6), mul_pos (hA) (s5), mul_nonneg (mul_nonneg ((hA).le) (hB4)) hq2, mul_nonneg (mul_nonneg ((hA).le) (hB5)) (sub_nonneg.2 hQ2), hq7, congrArg (HMul.hMul (p5)) h3, congrArg (HMul.hMul (a * p5)) h4, congrArg (HMul.hMul (p5)) h5, h6, congrArg (HMul.hMul (a)) h6]
              · obtain rfl : q7 = 1 - p6 - p5 + a * p6 + a * p5 - a^2 * p5 := by linear_combination h7
                rcases r8 with h8 | h8
                · linarith [mul_pos (s3) (s5), mul_pos (ha0) (s3), mul_nonneg ((mul_pos (hA) (s6)).le) hq1, mul_nonneg ((mul_pos (ha0) (s6)).le) (sub_nonneg.2 hQ1), congrArg (HMul.hMul (p5)) h3, h4, congrArg (HMul.hMul (a)) h4, h5, h8] -- N:3_4_5_6_8_0_322
                · linarith [pow_pos s5 2, mul_pos (s4) (s5), mul_pos (hA) (s5), mul_nonneg ((mul_pos (ha0) (s6)).le) hq1, mul_nonneg (mul_nonneg ((hA).le) (hB4)) (sub_nonneg.2 hQ2), mul_nonneg ((pow_pos hA 2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (p5)) h3, congrArg (HMul.hMul (p4)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (a)) h3, h4, congrArg (HMul.hMul (a)) h4, congrArg (HMul.hMul (a * p5)) h4, congrArg (HMul.hMul (a * p3)) h4, congrArg (HMul.hMul (a^2)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (a)) h5, h6, h8] -- N:3_4_5_6_8_1_323

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z6 w3 w4 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_5_7_1_0_324
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_4_5_7_2_0_325
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_4_5_7_2_1_326

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z5 w3 w4 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_6_7_1_0_327
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_4_6_7_2_0_328
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_4_6_7_2_1_329

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z4 w3 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_5_6_7_1_0_330
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_5_6_7_2_0_331
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_5_6_7_2_1_332

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_4_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 z3 w4 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:4_5_6_7_1_0_333
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:4_5_6_7_2_0_334
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:4_5_6_7_2_1_335

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_5_6 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (z7 : p7 = 0)
    : False := by
  subst z7 w2 w3 w4 w5 w6
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_5_6_1_0_336
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 - a + a^2 := by linear_combination h2 -- N:2_3_4_5_6_2_0_337
      linarith [s2, mul_nonneg ((ha0).le) hq1, hq2]
    · obtain rfl : q2 = 1 - p2 - a + a^2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, mul_nonneg ((ha0).le) hq2, h3] -- N:2_3_4_5_6_3_0_338
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq1, mul_nonneg ((s2).le) hq2, h4] -- N:2_3_4_5_6_4_0_339
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, mul_nonneg ((s3).le) hq2, h5] -- N:2_3_4_5_6_5_0_340
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s5).le) hq1, mul_nonneg ((s4).le) hq2, h6] -- N:2_3_4_5_6_6_0_341
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA) (s6), mul_nonneg ((s5).le) hq2, h7] -- N:2_3_4_5_6_7_0_342
              · linarith [mul_pos (s2) (s5), mul_nonneg ((ha0).le) (hB5), mul_nonneg ((mul_pos (hA) (s4)).le) hq2, h6, congrArg (HMul.hMul (a)) h6, h7] -- N:2_3_4_5_6_7_1_343

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_5_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z6 w2 w3 w4 w5 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_5_7_1_0_344
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_4_5_7_2_0_345
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 - p2 + a * p2 := by linear_combination h3 -- N:2_3_4_5_7_3_0_346
        linarith [s3, mul_nonneg ((s2).le) hq1, hq3]
      · obtain rfl : q3 = 1 - p3 - p2 + a * p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq1, mul_nonneg ((ha0).le) hq3, h4] -- N:2_3_4_5_7_4_0_347
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, mul_nonneg ((s2).le) hq3, h5] -- N:2_3_4_5_7_5_0_348
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA) (s5), mul_nonneg ((s3).le) hq3, h6] -- N:2_3_4_5_7_6_0_349
            · linarith [pow_pos s3 2, mul_pos (hA) (s4), pow_pos hA 2, mul_pos (ha0) (s5), mul_nonneg (mul_nonneg ((s2).le) (hB5)) hq1, mul_nonneg (mul_nonneg ((ha0).le) (hB4)) (sub_nonneg.2 hQ1), mul_nonneg (hB3) hq3, mul_nonneg (mul_nonneg ((s2).le) (hB3)) hq3, mul_nonneg ((mul_pos (hA) (s2)).le) hq3, h2, congrArg (HMul.hMul (p4)) h2, congrArg (HMul.hMul (p2)) h4, h5, h6, congrArg (HMul.hMul (p2)) h6] -- N:2_3_4_5_7_6_1_350

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z5 w2 w3 w4 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_6_7_1_0_351
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_4_6_7_2_0_352
    · rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, h3] -- N:2_3_4_6_7_3_0_353
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p3 + a * p3 := by linear_combination h4 -- N:2_3_4_6_7_4_0_354
          linarith [s4, mul_nonneg ((s3).le) hq1, hq4]
        · obtain rfl : q4 = 1 - p4 - p3 + a * p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA) (s4), mul_nonneg ((ha0).le) hq4, h5] -- N:2_3_4_6_7_5_0_355
          · linarith [mul_pos (hA) (s3), mul_pos (ha0) (s4), mul_nonneg ((hA).le) hq4, h5] -- N:2_3_4_6_7_5_1_356

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z4 w2 w3 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_5_6_7_1_0_357
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_5_6_7_2_0_358
    · rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, h3] -- N:2_3_5_6_7_3_0_359
      · rcases r4 with h4 | h4
        · linarith [mul_pos (hA) (s3), h4] -- N:2_3_5_6_7_4_0_360
        · linarith [ha0, mul_nonneg (hB3) hq1, h4] -- N:2_3_5_6_7_4_1_361

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_4_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (z3 : p3 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z3 w2 w4 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_4_5_6_7_1_0_362
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_4_5_6_7_2_0_363
    · rcases r3 with h3 | h3
      · linarith [mul_pos (hA) (s2), h3] -- N:2_4_5_6_7_3_0_364
      · linarith [ha0, mul_nonneg (hB2) hq1, h3] -- N:2_4_5_6_7_3_1_365

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_3_4_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst z2 w3 w4 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:3_4_5_6_7_1_0_366
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [mul_pos (ha0) (hA), h2] -- N:3_4_5_6_7_2_0_367
    · linarith [hA, mul_nonneg ((ha0).le) (sub_nonneg.2 hQ1), h2] -- N:3_4_5_6_7_2_1_368

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma b9_2_3_4_5_6_7 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q10 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1)
    (r9 : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1)
    (r10 : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1)
    (s2 : 0 < p2) (w2 : q7 = 0)
    (s3 : 0 < p3) (w3 : q6 = 0)
    (s4 : 0 < p4) (w4 : q5 = 0)
    (s5 : 0 < p5) (w5 : q4 = 0)
    (s6 : 0 < p6) (w6 : q3 = 0)
    (s7 : 0 < p7) (w7 : q2 = 0)
    : False := by
  subst w2 w3 w4 w5 w6 w7
  have hA : 0 < 1 - a := by linarith
  have hB2 : 0 ≤ 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  have hB7 : 0 ≤ 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -a := by linear_combination h1 -- N:2_3_4_5_6_7_1_0_369
    linarith [ha0, hq1]
  · obtain rfl : q1 = 1 - a := by linear_combination h1
    rcases r2 with h2 | h2
    · linarith [s2, mul_nonneg ((ha0).le) hq1, h2] -- N:2_3_4_5_6_7_2_0_370
    · rcases r3 with h3 | h3
      · linarith [s3, mul_nonneg ((s2).le) hq1, h3] -- N:2_3_4_5_6_7_3_0_371
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq1, h4] -- N:2_3_4_5_6_7_4_0_372
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s4).le) hq1, h5] -- N:2_3_4_5_6_7_5_0_373
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s5).le) hq1, h6] -- N:2_3_4_5_6_7_6_0_374
            · rcases r7 with h7 | h7
              · linarith [s7, mul_nonneg ((s6).le) hq1, h7] -- N:2_3_4_5_6_7_7_0_375
              · rcases r8 with h8 | h8
                · linarith [mul_pos (hA) (s7), h8] -- N:2_3_4_5_6_7_8_0_376
                · linarith [ha0, mul_nonneg (hB7) hq1, h8] -- N:2_3_4_5_6_7_8_1_377


lemma nine_p1r {a p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℝ}
    (ha : 0 ≤ a) (hA1 : a ≤ 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7) (hp8 : 0 ≤ p8)
    (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ10 : q10 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (r9 : q9 + a * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 0 ∨ q9 + a * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1)
    (r10 : q10 + a * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + p8 * q2 + q1 = 0 ∨ q10 + a * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + p8 * q2 + q1 = 1)
    : a = 0 ∨ a = 1 := by
  by_contra hne
  push Not at hne
  have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm hne.1)
  have ha1 : a < 1 := lt_of_le_of_ne hA1 hne.2
  have hq1p : 0 < q1 := by rcases r1 with h | h <;> linarith
  have n0 : 0 ≤ a * q8 := mul_nonneg ha hq8
  have n1 : 0 ≤ p2 * q7 := mul_nonneg hp2 hq7
  have n2 : 0 ≤ p3 * q6 := mul_nonneg hp3 hq6
  have n3 : 0 ≤ p4 * q5 := mul_nonneg hp4 hq5
  have n4 : 0 ≤ p5 * q4 := mul_nonneg hp5 hq4
  have n5 : 0 ≤ p6 * q3 := mul_nonneg hp6 hq3
  have n6 : 0 ≤ p7 * q2 := mul_nonneg hp7 hq2
  have n7 : 0 ≤ p8 * q1 := mul_nonneg hp8 hq1
  have t9 : q9 + a * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1 := by rcases r9 with h | h <;> linarith
  have hz9 : q9 = 0 := by linarith
  have m0 : a * q8 = 0 := by linarith
  have m1 : p2 * q7 = 0 := by linarith
  have m2 : p3 * q6 = 0 := by linarith
  have m3 : p4 * q5 = 0 := by linarith
  have m4 : p5 * q4 = 0 := by linarith
  have m5 : p6 * q3 = 0 := by linarith
  have m6 : p7 * q2 = 0 := by linarith
  have m7 : p8 * q1 = 0 := by linarith
  have hz8 : q8 = 0 := (mul_eq_zero.mp m0).resolve_left ha0.ne'
  have hzp8 : p8 = 0 := (mul_eq_zero.mp m7).resolve_right hq1p.ne'
  have hw2 : 0 < p2 → q7 = 0 := fun s => (mul_eq_zero.mp m1).resolve_left s.ne'
  have hw3 : 0 < p3 → q6 = 0 := fun s => (mul_eq_zero.mp m2).resolve_left s.ne'
  have hw4 : 0 < p4 → q5 = 0 := fun s => (mul_eq_zero.mp m3).resolve_left s.ne'
  have hw5 : 0 < p5 → q4 = 0 := fun s => (mul_eq_zero.mp m4).resolve_left s.ne'
  have hw6 : 0 < p6 → q3 = 0 := fun s => (mul_eq_zero.mp m5).resolve_left s.ne'
  have hw7 : 0 < p7 → q2 = 0 := fun s => (mul_eq_zero.mp m6).resolve_left s.ne'
  subst hz9 hz8 hzp8
  have r8' : a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 ∨ a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 1 := by
    rcases r8 with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have r9' : p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 0 ∨ p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + 1 = 1 := by
    rcases r9 with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have r10' : q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 0 ∨ q10 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + q1 = 1 := by
    rcases r10 with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  rcases hp2.eq_or_lt with z2 | s2 <;>
    rcases hp3.eq_or_lt with z3 | s3 <;>
    rcases hp4.eq_or_lt with z4 | s4 <;>
    rcases hp5.eq_or_lt with z5 | s5 <;>
    rcases hp6.eq_or_lt with z6 | s6 <;>
    rcases hp7.eq_or_lt with z7 | s7
  · exact b9_e ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm z5.symm z6.symm z7.symm
  · exact b9_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm z5.symm z6.symm s7 (hw7 s7)
  · exact b9_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm z5.symm s6 (hw6 s6) z7.symm
  · exact b9_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm s5 (hw5 s5) z6.symm z7.symm
  · exact b9_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm z4.symm s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_4 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) z5.symm z6.symm z7.symm
  · exact b9_4_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) z5.symm z6.symm s7 (hw7 s7)
  · exact b9_4_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) z5.symm s6 (hw6 s6) z7.symm
  · exact b9_4_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_4_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) s5 (hw5 s5) z6.symm z7.symm
  · exact b9_4_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_4_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_4_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm z3.symm s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_3 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm z5.symm z6.symm z7.symm
  · exact b9_3_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm z5.symm z6.symm s7 (hw7 s7)
  · exact b9_3_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm z5.symm s6 (hw6 s6) z7.symm
  · exact b9_3_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_3_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm s5 (hw5 s5) z6.symm z7.symm
  · exact b9_3_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_3_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_3_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) z4.symm s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_3_4 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) z5.symm z6.symm z7.symm
  · exact b9_3_4_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) z5.symm z6.symm s7 (hw7 s7)
  · exact b9_3_4_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) z5.symm s6 (hw6 s6) z7.symm
  · exact b9_3_4_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_3_4_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) z6.symm z7.symm
  · exact b9_3_4_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_3_4_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_3_4_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      z2.symm s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm z5.symm z6.symm z7.symm
  · exact b9_2_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm z5.symm z6.symm s7 (hw7 s7)
  · exact b9_2_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm z5.symm s6 (hw6 s6) z7.symm
  · exact b9_2_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm s5 (hw5 s5) z6.symm z7.symm
  · exact b9_2_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_2_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_2_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm z4.symm s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_4 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) z5.symm z6.symm z7.symm
  · exact b9_2_4_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) z5.symm z6.symm s7 (hw7 s7)
  · exact b9_2_4_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) z5.symm s6 (hw6 s6) z7.symm
  · exact b9_2_4_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_4_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) s5 (hw5 s5) z6.symm z7.symm
  · exact b9_2_4_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_2_4_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_2_4_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) z3.symm s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_3 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm z5.symm z6.symm z7.symm
  · exact b9_2_3_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm z5.symm z6.symm s7 (hw7 s7)
  · exact b9_2_3_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm z5.symm s6 (hw6 s6) z7.symm
  · exact b9_2_3_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_3_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm s5 (hw5 s5) z6.symm z7.symm
  · exact b9_2_3_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_2_3_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_2_3_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) z4.symm s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_3_4 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) z5.symm z6.symm z7.symm
  · exact b9_2_3_4_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) z5.symm z6.symm s7 (hw7 s7)
  · exact b9_2_3_4_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) z5.symm s6 (hw6 s6) z7.symm
  · exact b9_2_3_4_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) z5.symm s6 (hw6 s6) s7 (hw7 s7)
  · exact b9_2_3_4_5 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) z6.symm z7.symm
  · exact b9_2_3_4_5_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) z6.symm s7 (hw7 s7)
  · exact b9_2_3_4_5_6 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) z7.symm
  · exact b9_2_3_4_5_6_7 ha0 ha1 hp2 hp3 hp4 hp5 hp6 hp7 hP2 hP3 hP4 hP5 hP6 hP7 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq10 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ10 r1 r2 r3 r4 r5 r6 r7 r8' r9' r10'
      s2 (hw2 s2) s3 (hw3 s3) s4 (hw4 s4) s5 (hw5 s5) s6 (hw6 s6) s7 (hw7 s7)

lemma nine_p1 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (hd : P.natDegree = 9) :
    P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  have hp9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  have hp10 : P.coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e1 : Q.coeff 1 + P.coeff 1 = 0 ∨ Q.coeff 1 + P.coeff 1 = 1 := by
    have e := hR 1; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e2 : Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 0 ∨ Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 1 := by
    have e := hR 2; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c2, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e3 : Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 0 ∨ Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 1 := by
    have e := hR 3; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c3, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e4 : Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 + P.coeff 4 = 0 ∨ Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 + P.coeff 4 = 1 := by
    have e := hR 4; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c4, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e5 : Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + P.coeff 5 = 0 ∨ Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + P.coeff 5 = 1 := by
    have e := hR 5; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c5, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e6 : Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 0 ∨ Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 1 := by
    have e := hR 6; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c6, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e7 : Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + P.coeff 7 = 0 ∨ Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + P.coeff 7 = 1 := by
    have e := hR 7; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c7, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e8 : Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 + P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + P.coeff 7 * Q.coeff 1 + P.coeff 8 = 0 ∨ Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 + P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + P.coeff 7 * Q.coeff 1 + P.coeff 8 = 1 := by
    have e := hR 8; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c8, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e9 : Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + P.coeff 7 * Q.coeff 2 + P.coeff 8 * Q.coeff 1 + 1 = 0 ∨ Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + P.coeff 7 * Q.coeff 2 + P.coeff 8 * Q.coeff 1 + 1 = 1 := by
    have e := hR 9; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c9, hp0, hq0, hp9] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  have e10 : Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 + P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + P.coeff 7 * Q.coeff 3 + P.coeff 8 * Q.coeff 2 + Q.coeff 1 = 0 ∨ Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 + P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + P.coeff 7 * Q.coeff 3 + P.coeff 8 * Q.coeff 2 + Q.coeff 1 = 1 := by
    have e := hR 10; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c10, hp0, hq0, hp9, hp10] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  exact nine_p1r (hp 1) (hP1 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7) (hp 8)
    (hP1 2) (hP1 3) (hP1 4) (hP1 5) (hP1 6) (hP1 7)
    (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9) (hq 10)
    (hQ1 1) (hQ1 2) (hQ1 3) (hQ1 4) (hQ1 5) (hQ1 6) (hQ1 7) (hQ1 10)
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10

/-- Degree 9 with `P_1` and `P_8` already known to be `0` or `1`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 9 → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    (P.coeff 1 = 0 ∨ P.coeff 1 = 1) → (P.coeff 8 = 0 ∨ P.coeff 8 = 1) →
    IsZeroOne P

/-- The remaining core with `10 ≤ deg P`. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 10 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    IsZeroOne P

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 P Q hP hQ hp hq hp0 hq0 h9 hlt hR hgap hPpal hQpal htrinom
  rcases Nat.lt_or_ge P.natDegree 10 with h10 | h10
  · have hd : P.natDegree = 9 := by omega
    have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
    have hz1 := nine_p1 hP hQ hp hq hp0 hq0 hR' hd
    have hz8 : P.coeff 8 = 0 ∨ P.coeff 8 = 1 := by
      obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
      obtain ⟨hQr, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
      have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
      have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
      have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
          (P.reverse * Q.reverse).coeff n = 1 := by
        intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR' _
      have hdr9 : P.reverse.natDegree = 9 := by rw [hdr, hd]
      have rc1 : P.reverse.coeff 1 = P.coeff 8 := by rw [hcr 1 (by omega), hd]
      rw [← rc1]
      exact nine_p1 hPr hQr hpr hqr hpr0 hqr0 hRr hdr9
    exact h1 P Q hP hQ hp hq hp0 hq0 hd hlt hR hgap hPpal hQpal htrinom hz1 hz8
  · exact h2 P Q hP hQ hp hq hp0 hq0 h10 hlt hR hgap hPpal hQpal htrinom

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1
