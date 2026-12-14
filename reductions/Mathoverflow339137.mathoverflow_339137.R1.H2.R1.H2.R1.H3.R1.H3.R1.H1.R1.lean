import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree 9: the coefficients `P_2` and `P_7` are 0 or 1

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `deg P = 9 < deg Q`, `P` not a divisible trinomial, `P_1, P_8 ∈ {0, 1}`)
whose product is a `0, 1` polynomial with a zero coefficient below its degree, `P` is a `0, 1`
polynomial.

`main` proves that `P_2` and `P_7` are also `0` or `1`, up to two explicit families:

* if `0 < P_2 < 1`, then `R_2` gives `Q_2 = 1 - P_2 > 0` and `R_9 = Q_9 + P_1 Q_8 + ... + P_8 Q_1 + 1`
  forces `Q_9 = Q_7 = P_7 = 0` and `P_i Q_{9-i} = 0` for all `i`; each resulting support pattern
  (`P_1, P_8` and which of `P_3, ..., P_6` vanish) is refuted from `R_1, ..., R_13` (lemmas
  `b2_*`: a case split on the `0, 1` value of each `R_n`, then linear certificates found by an LP
  search, checked by `linarith`; the patterns with `P_1 = P_8 = 0` are `H4`, the others are refuted
  here), except
  - `P = 1 + a x^2 + b x^4 + x^9` (`b = 0` gives `H2`, `b > 0` gives `H3`), and
  - `0 < P_6 < 1` with `P_1 = P_3 = P_5 = P_7 = P_8 = 0`, which is refuted on the reversed pair
    (lemmas `t2_*`);
* `P_7` follows by applying the same argument to the reversed pair `(P.reverse, Q.reverse)`.

What is left:

* `H1`: degree 9 with `P_1, P_2, P_7, P_8 ∈ {0, 1}`;
* `H2`: the trinomial family `1 + b x^2 + x^9`;
* `H3`: the family `1 + a x^2 + b x^4 + x^9`;
* `H4`: the support patterns with `P_1 = P_8 = 0` (coefficient level: with `0 < P_2 < 1`, only the two
  shapes above survive).
-/

open Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

open Mathoverflow339137

-- Degree 9, P_2 fractional: the support patterns

set_option maxHeartbeats 4000000 in
lemma b2_01_e {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z4 z5 z6 z7 o8 w1 w7
  have hA2 : 0 < 1 - p2 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq4]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = 0 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 + p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), hq6, mul_nonneg ((hA2).le) hq6]
            · obtain rfl : q6 = 1 - p2 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p2 + p2^2 - p2^3 + p2^4 := by linear_combination h8
                  linarith [pow_pos hA2 2, mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((pow_pos s2 2).le) (sub_nonneg.2 hQ4), hq8]
                · obtain rfl : q8 = -p2 + p2^2 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (s2) (hA2), mul_nonneg ((pow_pos s2 2).le) (sub_nonneg.2 hQ4), hq8]
              · linarith [h7]
          · obtain rfl : q5 = 1 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 + p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), hq6, mul_nonneg ((hA2).le) hq6]
            · obtain rfl : q6 = 1 - p2 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s2, h7]
              · linarith [hA2, h7]
      · obtain rfl : q3 = 1 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq4]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p2 := by linear_combination h5
            linarith [s2, hq5]
          · obtain rfl : q5 = 1 - p2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p2 + p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), hq6, mul_nonneg ((hA2).le) hq6]
            · obtain rfl : q6 = 1 - p2 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [mul_pos (s2) (hA2), h7]
              · linarith [s2, mul_nonneg ((hA2).le) hq2, h7]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_3 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP3 : p3 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z4 z5 z6 z7 o8 w1 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq4]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 - p2 + 2 * p2 * p3 := by linear_combination h5
            linarith [mul_pos (hA2) (s3), mul_pos (s2) (hA2), mul_nonneg (mul_nonneg ((s2).le) (hB3)) (sub_nonneg.2 hQ2), hq5, mul_nonneg ((s2).le) hq5]
          · obtain rfl : q5 = 1 - p3 - p2 + 2 * p2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_nonneg ((s3).le) (hB3), mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg (mul_nonneg ((s3).le) (hB3)) hq2, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), h6, congrArg (HMul.hMul (p2)) h6]
            · rcases r7 with h7 | h7
              · linarith [s3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), mul_nonneg ((hA2).le) hq4, mul_nonneg ((s2).le) hq5, mul_nonneg ((hA2).le) (sub_nonneg.2 hQ5), h6, h7]
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p3 + p3^2 + p2 * p3 - 2 * p2 * p3^2 := by linear_combination h8
                  linarith [hA2, s2, mul_nonneg ((s3).le) hq5, hq8]
                · obtain rfl : q8 = -p3 + p3^2 + p2 * p3 - 2 * p2 * p3^2 := by linear_combination h8
                  linarith [pow_pos s3 2, pow_pos hA2 2, mul_pos (s2) (s3), mul_pos (s2) (hA2), mul_nonneg ((pow_pos hA2 2).le) hq4, mul_nonneg ((pow_pos hA2 2).le) hq5, mul_nonneg ((s2).le) hq8, h6, congrArg (HMul.hMul (p2)) h6, h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p2)) h7]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_4 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP4 : p4 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ6 : q6 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z5 z6 z7 o8 w1 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 - p2 + 2 * p2 * p4 + p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (hA2) (s4), mul_nonneg ((s2).le) hq4, hq6]
            · obtain rfl : q6 = 1 - p4 - p2 + 2 * p2 * p4 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p4 - p2 + p4^2 + 2 * p2 * p4 + p2^2 - 3 * p2^2 * p4 - p2^3 + p2^4 := by linear_combination h8
                  linarith [pow_pos hA2 2, mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((s4).le) hq4, mul_nonneg ((s2).le) hq6, hq8]
                · obtain rfl : q8 = -p4 - p2 + p4^2 + 2 * p2 * p4 + p2^2 - 3 * p2^2 * p4 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (pow_pos s2 2) (s4), mul_pos (pow_pos s2 2) (hA2), mul_nonneg ((s4).le) hq4, mul_nonneg ((mul_pos (s2) (hA2)).le) hq4, hq8]
              · linarith [h7]
          · linarith [h5]
      · obtain rfl : q3 = 1 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [s2, h5]
          · linarith [hA2, h5]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_5 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    : False := by
  subst z1 z3 z4 z6 z7 o8 w1 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), h4]
        · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h4]
      · obtain rfl : q3 = 1 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), h4]
        · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h4]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_6 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z4 z5 z7 o8 w1 w3 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq4]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = 0 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p6 - p2 + p2^2 - p2^3 := by linear_combination h6
              linarith [s6, mul_nonneg ((s2).le) hq4, hq6]
            · obtain rfl : q6 = 1 - p6 - p2 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p6 - p2 + 2 * p2 * p6 + p2^2 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (hA2) (s6), pow_pos hA2 2, mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((s2).le) hq6, hq8]
                · obtain rfl : q8 = -p6 - p2 + 2 * p2 * p6 + p2^2 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (hA2) (s6), mul_nonneg ((s2).le) hq6, hq8]
              · linarith [h7]
          · obtain rfl : q5 = 1 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -p6 - p2 + p2^2 - p2^3 := by linear_combination h6
              linarith [s6, mul_nonneg ((s2).le) hq4, hq6]
            · obtain rfl : q6 = 1 - p6 - p2 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s2, h7]
              · linarith [hA2, h7]
      · linarith [h3]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_34 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w5 : q5 = 0)
    : False := by
  subst z1 z5 z6 z7 o8 w1 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA2) (s3), mul_nonneg ((s2).le) (hB3), h5]
          · linarith [mul_pos (s2) (s3), mul_pos (s2) (hA2), mul_nonneg (mul_nonneg ((hA2).le) (hB3)) hq2, h5, congrArg (HMul.hMul (p2)) h5]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_35 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    : False := by
  subst z1 z4 z6 z7 o8 w1 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), h4]
        · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h4]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_36 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP3 : p3 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z4 z5 z7 o8 w1 w3 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq4]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -p3 + p2 * p3 := by linear_combination h5
            linarith [hA2, hq5, h3, congrArg (HMul.hMul (p2)) h3]
          · obtain rfl : q5 = 1 - p3 + p2 * p3 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s2).le) hq4, h6]
            · rcases r7 with h7 | h7
              · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h7]
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p6 - p3 + p3^2 + p2 * p6 - p2 * p3^2 := by linear_combination h8
                  linarith [hA2, s2, mul_nonneg ((s6).le) hq2, hq8, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3]
                · obtain rfl : q8 = -p6 - p3 + p3^2 + p2 * p6 - p2 * p3^2 := by linear_combination h8
                  linarith [s2, mul_nonneg ((s6).le) hq2, hq8, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_45 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq6 : 0 ≤ q6) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ6 : q6 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z6 z7 o8 w1 w4 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, h5]
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 + p2 * p4 := by linear_combination h6
              linarith [mul_pos (hA2) (s4), hq6]
            · obtain rfl : q6 = 1 - p4 + p2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [hA2, h5, congrArg (HMul.hMul (p2)) h5, h7]
              · linarith [s2, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p5)) h7]
      · obtain rfl : q3 = 1 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, s2, h5]
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 + p2 * p4 := by linear_combination h6
              linarith [mul_pos (s4) (s5), hq6, congrArg (HMul.hMul (p4)) h5]
            · obtain rfl : q6 = 1 - p4 + p2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s4, mul_nonneg ((s5).le) hq2, h7]
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p5 - p2 + p2 * p4 - p2^2 * p4 := by linear_combination h8
                  linarith [s5, s2, hq8, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p2^2)) h5, h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]
                · obtain rfl : q8 = -p5 - p2 + p2 * p4 - p2^2 * p4 := by linear_combination h8
                  linarith [s5, s2, hq8, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p2^2)) h5, h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_46 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1) (hQ6 : q6 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z5 z7 o8 w1 w3 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p6 - p4 - p2 + 2 * p2 * p4 + p2^2 - p2^3 := by linear_combination h6
              linarith [s6, mul_nonneg ((s4).le) hq2, mul_nonneg ((s2).le) hq4, hq6]
            · obtain rfl : q6 = 1 - p6 - p4 - p2 + 2 * p2 * p4 + p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p6 - p4 - p2 + p4^2 + 2 * p2 * p6 + 2 * p2 * p4 + p2^2 - 3 * p2^2 * p4 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (hA2) (s6), pow_pos hA2 2, mul_pos (s2) (hA2), pow_pos s2 2, mul_nonneg ((s4).le) hq4, mul_nonneg ((s2).le) hq6, hq8]
                · obtain rfl : q8 = -p6 - p4 - p2 + p4^2 + 2 * p2 * p6 + 2 * p2 * p4 + p2^2 - 3 * p2^2 * p4 - p2^3 + p2^4 := by linear_combination h8
                  linarith [mul_pos (hA2) (s6), mul_nonneg ((s4).le) hq4, mul_nonneg ((s2).le) hq6, hq8]
              · linarith [h7]
          · linarith [h5]
      · linarith [h3]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_56 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    : False := by
  subst z1 z3 z4 z7 o8 w1 w3 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), h4]
        · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h4]
      · linarith [h3]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_345 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq8 : 0 ≤ q8)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ8 : q8 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z6 z7 o8 w1 w4 w5 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s3).le) hq2, mul_nonneg (hB3) (sub_nonneg.2 hQ2), h5]
          · rcases r6 with h6 | h6
            · linarith [mul_nonneg ((s3).le) (hB3), mul_pos (hA2) (s4), h6]
            · rcases r7 with h7 | h7
              · linarith [s5, mul_nonneg ((s5).le) hq2, mul_nonneg (hB4) hq2, mul_nonneg (hB5) (sub_nonneg.2 hQ2), mul_nonneg ((s4).le) (sub_nonneg.2 hQ2), mul_nonneg (hB3) hq3, h4, congrArg (HMul.hMul (p3)) h4, h5, congrArg (HMul.hMul (p2)) h5, h6, h7]
              · rcases r8 with h8 | h8
                · obtain rfl : q8 = -1 - p5 + p3 * p5 := by linear_combination h8
                  linarith [hA2, s2, mul_nonneg ((s5).le) hq3, hq8]
                · obtain rfl : q8 = -p5 + p3 * p5 := by linear_combination h8
                  linarith [mul_pos (hA2) (s3), mul_pos (s2) (s5), mul_pos (s2) (s4), mul_pos (s2) (hA2), mul_nonneg ((s3).le) hq8, mul_nonneg ((pow_pos s3 2).le) hq8, mul_nonneg ((hA2).le) hq8, mul_nonneg ((mul_pos (hA2) (s4)).le) hq8, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p5^2)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p3)) h4, congrArg (HMul.hMul (p3 * p5)) h4, congrArg (HMul.hMul (p3 * p4)) h4, congrArg (HMul.hMul (p3^2)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p4)) h4, congrArg (HMul.hMul (p2 * p3)) h4, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4 * p5)) h5, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p2 * p3)) h5, congrArg (HMul.hMul (p2^2)) h5, h6, congrArg (HMul.hMul (p5)) h6, congrArg (HMul.hMul (p4)) h6, congrArg (HMul.hMul (p3 * p5)) h6, congrArg (HMul.hMul (p2^2)) h6, h7, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p2 * p5)) h7, congrArg (HMul.hMul (p2^2)) h7]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_346 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w5 : q5 = 0)
    : False := by
  subst z1 z5 z7 o8 w1 w3 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [hA2, h3, congrArg (HMul.hMul (p2)) h3, h5]
          · linarith [s2, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p3)) h5]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_356 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    : False := by
  subst z1 z4 z7 o8 w1 w3 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, h3]
      · rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (p3)) h4]
        · linarith [hA2, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h4]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq6 : 0 ≤ q6)
    (hQ2 : q2 ≤ 1) (hQ6 : q6 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z3 z7 o8 w1 w3 w4 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, h5]
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p6 - p4 + p2 * p4 := by linear_combination h6
              linarith [s6, mul_nonneg ((s4).le) hq2, hq6]
            · obtain rfl : q6 = 1 - p6 - p4 + p2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [hA2, h5, congrArg (HMul.hMul (p2)) h5, h7]
              · linarith [s2, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p5)) h7]
      · linarith [h3]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_01_3456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (z1 : p1 = 0)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst z1 z7 o8 w1 w3 w4 w5 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, h3]
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, hA2, h3, congrArg (HMul.hMul (p2)) h3, h5]
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s4).le) hq2, h6]
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA2) (s5), h7]
              · linarith [s4, congrArg (HMul.hMul (p5)) h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2^2)) h3, h4, congrArg (HMul.hMul (p3)) h5, congrArg (HMul.hMul (p2)) h5, h7]
  · linarith [h1]

set_option maxHeartbeats 4000000 in
lemma b2_10_e {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z3 z4 z5 z6 z7 z8 w7
  have hA2 : 0 < 1 - p2 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -2 * p2 + p2^2 := by linear_combination h4
          linarith [s2, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 + 2 * p2 - 2 * p2^2 := by linear_combination h5
            linarith [s2, mul_nonneg ((hA2).le) hq4, hq5, mul_nonneg ((hA2).le) hq5]
          · obtain rfl : q5 = 2 * p2 - 2 * p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -3 * p2 + 4 * p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (s2) (hA2), mul_nonneg ((mul_pos (s2) (hA2)).le) hq5, hq6, mul_nonneg ((s2).le) hq6]
            · obtain rfl : q6 = 1 - 3 * p2 + 4 * p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [pow_pos hA2 2, pow_pos s2 2, mul_nonneg ((pow_pos s2 2).le) hq5, h7, congrArg (HMul.hMul (p2)) h7]
              · linarith [mul_pos (s2) (pow_pos hA2 2), h7]

set_option maxHeartbeats 4000000 in
lemma b2_10_3 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hP3 : p3 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w6 : q6 = 0)
    : False := by
  subst o1 z4 z5 z6 z7 z8 w6
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = p3 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq3, hq4]
        · obtain rfl : q4 = 1 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 - 2 * p3 + 2 * p2 + 2 * p2 * p3 - 2 * p2^2 := by linear_combination h5
            linarith [s3, mul_nonneg ((s2).le) hq3, mul_nonneg ((hA2).le) (sub_nonneg.2 hQ3), hq5]
          · obtain rfl : q5 = -2 * p3 + 2 * p2 + 2 * p2 * p3 - 2 * p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s2) (s3), mul_pos (s2) (hA2), mul_nonneg ((s3).le) hq3, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), hq5, mul_nonneg ((s3).le) hq5, mul_nonneg ((hA2).le) hq5, h6, congrArg (HMul.hMul (p2)) h6]
            · linarith [mul_pos (hA2) (s3), mul_nonneg ((pow_pos hA2 2).le) hq2, mul_nonneg (mul_nonneg ((s2).le) (hB3)) hq3, mul_nonneg ((mul_pos (hA2) (s3)).le) (sub_nonneg.2 hQ3), h6]

set_option maxHeartbeats 4000000 in
lemma b2_10_4 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP4 : p4 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z3 z5 z6 z7 z8 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [s4, s2, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [pow_pos s2 2, hq4, h5]
          · linarith [s4, mul_nonneg ((s2).le) hq2, h5]

set_option maxHeartbeats 4000000 in
lemma b2_10_5 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP5 : p5 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z3 z4 z6 z7 z8 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s2, mul_nonneg ((s2).le) hq2, h4]
        · linarith [pow_pos hA2 2, h4]

set_option maxHeartbeats 4000000 in
lemma b2_10_6 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z4 z5 z7 z8 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_10_34 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z5 z6 z7 z8 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg (hB3) (sub_nonneg.2 hQ2), mul_nonneg ((hA2).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA2) (s3), mul_nonneg ((s2).le) hq3, hq4, h5]
          · linarith [s4, mul_nonneg ((hA2).le) hq3, h5]

set_option maxHeartbeats 4000000 in
lemma b2_10_35 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z4 z6 z7 z8 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), hq3, h4]
        · linarith [s3, mul_nonneg ((hA2).le) hq2, h4]

set_option maxHeartbeats 4000000 in
lemma b2_10_36 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP3 : p3 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z4 z5 z7 z8 w3 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (hA2) (s3), hq4, h3, congrArg (HMul.hMul (p2)) h3]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 - p3 + p2 + p2 * p3 - p2^2 := by linear_combination h5
            linarith [s3, hA2, hq5, congrArg (HMul.hMul (p2)) h3]
          · obtain rfl : q5 = -p3 + p2 + p2 * p3 - p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s3).le) hq4, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h6]
            · rcases r7 with h7 | h7
              · linarith [pow_pos s3 2, mul_pos (hA2) (s3), mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ4), h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (p2^2 * p3)) h3, h7, congrArg (HMul.hMul (p3)) h7]
              · linarith [s6, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h6, h7]

set_option maxHeartbeats 4000000 in
lemma b2_10_45 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq6 : 0 ≤ q6)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ6 : q6 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z3 z6 z7 z8 w4 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, s2, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h5]
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 + p2 * p4 := by linear_combination h6
              linarith [mul_pos (hA2) (s4), hq6]
            · obtain rfl : q6 = 1 - p4 + p2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s4, s2, mul_nonneg (hB5) hq6, mul_nonneg ((s4).le) hq6, mul_nonneg ((hA2).le) hq6, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]
              · linarith [mul_pos (s2) (s4), h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p4)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]

set_option maxHeartbeats 4000000 in
lemma b2_10_46 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z5 z7 z8 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_10_56 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z4 z7 z8 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_10_345 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    : False := by
  subst o1 z6 z7 z8 w4 w5 w6
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, hq3, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s3).le) hq2, mul_nonneg ((s2).le) hq3, h5]
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA2) (s4), mul_nonneg ((s3).le) hq3, h6]
            · linarith [s3, mul_nonneg (hB4) hq2, mul_nonneg (hB3) hq3, h6]

set_option maxHeartbeats 4000000 in
lemma b2_10_346 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z5 z7 z8 w3 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s3).le) hq2, hq4, h3, congrArg (HMul.hMul (p2)) h3]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA2) (s3), hq4, h5]
          · linarith [s4, h3, congrArg (HMul.hMul (p2)) h3, h5]

set_option maxHeartbeats 4000000 in
lemma b2_10_356 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z4 z7 z8 w3 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · linarith [mul_pos (hA2) (s3), h3, congrArg (HMul.hMul (p2)) h3, h4]
        · linarith [hA2, mul_nonneg ((s3).le) (sub_nonneg.2 hQ2), congrArg (HMul.hMul (p2)) h3, h4]

set_option maxHeartbeats 4000000 in
lemma b2_10_456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z7 z8 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_10_3456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (z8 : p8 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z7 z8 w3 w4 w5 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = -1 := by linear_combination h1
    linarith [hA2, s2, hq1]
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq2, h3, congrArg (HMul.hMul (p2)) h3, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, hB4, h3, congrArg (HMul.hMul (p2)) h3, h4, h5]
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s5).le) hq2, congrArg (HMul.hMul (p6)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p4)) h3, h4, congrArg (HMul.hMul (p3)) h4, h5, congrArg (HMul.hMul (p2)) h5, h6, congrArg (HMul.hMul (p3)) h6, congrArg (HMul.hMul (p2)) h6]
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA2) (s5), h7]
              · linarith [s6, congrArg (HMul.hMul (p4)) h3, congrArg (HMul.hMul (p2)) h3, h4, congrArg (HMul.hMul (p3)) h4, h5, congrArg (HMul.hMul (p2)) h5, h6, h7]

set_option maxHeartbeats 4000000 in
lemma b2_11_e {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z3 z4 z5 z6 z7 o8 w1 w7
  have hA2 : 0 < 1 - p2 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -2 * p2 + p2^2 := by linear_combination h4
          linarith [s2, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 + 2 * p2 - 2 * p2^2 := by linear_combination h5
            linarith [s2, mul_nonneg ((hA2).le) hq4, hq5, mul_nonneg ((hA2).le) hq5]
          · obtain rfl : q5 = 2 * p2 - 2 * p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · obtain rfl : q6 = -3 * p2 + 4 * p2^2 - p2^3 := by linear_combination h6
              linarith [mul_pos (s2) (hA2), mul_nonneg ((mul_pos (s2) (hA2)).le) hq5, hq6, mul_nonneg ((s2).le) hq6]
            · obtain rfl : q6 = 1 - 3 * p2 + 4 * p2^2 - p2^3 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [pow_pos hA2 2, pow_pos s2 2, mul_nonneg ((pow_pos s2 2).le) hq5, h7, congrArg (HMul.hMul (p2)) h7]
              · linarith [mul_pos (s2) (pow_pos hA2 2), h7]

set_option maxHeartbeats 4000000 in
lemma b2_11_3 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hP3 : p3 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w6 : q6 = 0)
    : False := by
  subst o1 z4 z5 z6 z7 o8 w1 w6
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = p3 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (s2) (hA2), hq3, hq4]
        · obtain rfl : q4 = 1 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 - 2 * p3 + 2 * p2 + 2 * p2 * p3 - 2 * p2^2 := by linear_combination h5
            linarith [s3, mul_nonneg ((s2).le) hq3, mul_nonneg ((hA2).le) (sub_nonneg.2 hQ3), hq5]
          · obtain rfl : q5 = -2 * p3 + 2 * p2 + 2 * p2 * p3 - 2 * p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s2) (s3), mul_pos (s2) (hA2), mul_nonneg ((s3).le) hq3, mul_nonneg ((pow_pos hA2 2).le) (sub_nonneg.2 hQ4), hq5, mul_nonneg ((s3).le) hq5, mul_nonneg ((hA2).le) hq5, h6, congrArg (HMul.hMul (p2)) h6]
            · linarith [mul_pos (hA2) (s3), mul_nonneg ((pow_pos hA2 2).le) hq2, mul_nonneg (mul_nonneg ((s2).le) (hB3)) hq3, mul_nonneg ((mul_pos (hA2) (s3)).le) (sub_nonneg.2 hQ3), h6]

set_option maxHeartbeats 4000000 in
lemma b2_11_4 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP4 : p4 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z3 z5 z6 z7 o8 w1 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [s4, s2, mul_nonneg ((s2).le) hq2, hq4]
        · obtain rfl : q4 = 1 - p4 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [pow_pos s2 2, hq4, h5]
          · linarith [s4, mul_nonneg ((s2).le) hq2, h5]

set_option maxHeartbeats 4000000 in
lemma b2_11_5 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z3 z4 z6 z7 o8 w1 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s2, mul_nonneg ((s2).le) hq2, h4]
        · linarith [pow_pos hA2 2, h4]

set_option maxHeartbeats 4000000 in
lemma b2_11_6 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z4 z5 z7 o8 w1 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_11_34 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z5 z6 z7 o8 w1 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg (hB3) (sub_nonneg.2 hQ2), mul_nonneg ((hA2).le) hq3, hq4]
        · obtain rfl : q4 = 1 - p4 + p3 - 2 * p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA2) (s3), mul_nonneg ((s2).le) hq3, hq4, h5]
          · linarith [s4, mul_nonneg ((hA2).le) hq3, h5]

set_option maxHeartbeats 4000000 in
lemma b2_11_35 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z4 z6 z7 o8 w1 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), hq3, h4]
        · linarith [s3, mul_nonneg ((hA2).le) hq2, h4]

set_option maxHeartbeats 4000000 in
lemma b2_11_36 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP3 : p3 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z4 z5 z7 o8 w1 w3 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p2 + p2^2 := by linear_combination h4
          linarith [mul_pos (hA2) (s3), hq4, h3, congrArg (HMul.hMul (p2)) h3]
        · obtain rfl : q4 = 1 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = -1 - p3 + p2 + p2 * p3 - p2^2 := by linear_combination h5
            linarith [s3, hA2, hq5, congrArg (HMul.hMul (p2)) h3]
          · obtain rfl : q5 = -p3 + p2 + p2 * p3 - p2^2 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s3).le) hq4, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h6]
            · rcases r7 with h7 | h7
              · linarith [pow_pos s3 2, mul_pos (hA2) (s3), mul_nonneg (pow_nonneg hB3 2) (sub_nonneg.2 hQ4), h3, congrArg (HMul.hMul (p3)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2 * p3)) h3, congrArg (HMul.hMul (p2^2)) h3, congrArg (HMul.hMul (p2^2 * p3)) h3, h7, congrArg (HMul.hMul (p3)) h7]
              · linarith [s6, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h6, h7]

set_option maxHeartbeats 4000000 in
lemma b2_11_45 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq6 : 0 ≤ q6)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ6 : q6 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z3 z6 z7 o8 w1 w4 w5 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 + p2 := by linear_combination h3
        linarith [hA2, hq3]
      · obtain rfl : q3 = p2 + 0 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, s2, mul_nonneg ((s2).le) hq2, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s2).le) (sub_nonneg.2 hQ2), h5]
          · rcases r6 with h6 | h6
            · obtain rfl : q6 = -p4 + p2 * p4 := by linear_combination h6
              linarith [mul_pos (s4) (s5), pow_pos s4 2, hq6, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p4)) h5]
            · obtain rfl : q6 = 1 - p4 + p2 * p4 := by linear_combination h6
              rcases r7 with h7 | h7
              · linarith [s4, s2, mul_nonneg (hB5) hq6, mul_nonneg ((s4).le) hq6, mul_nonneg ((hA2).le) hq6, h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]
              · linarith [mul_pos (s2) (s4), h4, congrArg (HMul.hMul (p5)) h4, congrArg (HMul.hMul (p4)) h4, congrArg (HMul.hMul (p2)) h4, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p4)) h4, h5, congrArg (HMul.hMul (p5)) h5, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2)) h5, congrArg (HMul.hMul (p2 * p5)) h5, congrArg (HMul.hMul (p2 * p4)) h5, congrArg (HMul.hMul (p5)) h7, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p2)) h7]

set_option maxHeartbeats 4000000 in
lemma b2_11_46 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z5 z7 o8 w1 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_11_56 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z4 z7 o8 w1 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_11_345 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    : False := by
  subst o1 z6 z7 o8 w1 w4 w5 w6
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · obtain rfl : q3 = -1 - p3 + p2 := by linear_combination h3
        linarith [s3, hA2, hq3]
      · obtain rfl : q3 = -p3 + p2 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s2).le) hq2, hq3, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, mul_nonneg ((s3).le) hq2, mul_nonneg ((s2).le) hq3, h5]
          · rcases r6 with h6 | h6
            · linarith [mul_pos (hA2) (s4), mul_nonneg ((s3).le) hq3, h6]
            · linarith [s3, mul_nonneg (hB4) hq2, mul_nonneg (hB3) hq3, h6]

set_option maxHeartbeats 4000000 in
lemma b2_11_346 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4)
    (hQ2 : q2 ≤ 1) (hQ4 : q4 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (z5 : p5 = 0)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w5 : q5 = 0)
    : False := by
  subst o1 z5 z7 o8 w1 w3 w5
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · obtain rfl : q4 = -p4 - p2 + p2^2 := by linear_combination h4
          linarith [s4, mul_nonneg ((s3).le) hq2, hq4, h3, congrArg (HMul.hMul (p2)) h3]
        · obtain rfl : q4 = 1 - p4 - p2 + p2^2 := by linear_combination h4
          rcases r5 with h5 | h5
          · linarith [mul_pos (hA2) (s3), hq4, h5]
          · linarith [s4, h3, congrArg (HMul.hMul (p2)) h3, h5]

set_option maxHeartbeats 4000000 in
lemma b2_11_356 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 : ℝ}
    (hP3 : p3 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    : False := by
  subst o1 z4 z7 o8 w1 w3 w4
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · linarith [mul_pos (s2) (hA2), h4]
        · linarith [hA2, mul_nonneg ((s3).le) (sub_nonneg.2 hQ2), congrArg (HMul.hMul (p2)) h3, h4]

set_option maxHeartbeats 4000000 in
lemma b2_11_456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 : ℝ}
    (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (z3 : p3 = 0)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    : False := by
  subst o1 z3 z7 o8 w1 w3
  have hA2 : 0 < 1 - p2 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [hA2, h3]
      · linarith [s2, h3]

set_option maxHeartbeats 4000000 in
lemma b2_11_3456 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1)
    (hq2 : 0 ≤ q2)
    (hQ2 : q2 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (o1 : p1 = 1)
    (s2 : 0 < p2) (t2 : p2 < 1)
    (s3 : 0 < p3)
    (s4 : 0 < p4)
    (s5 : 0 < p5)
    (s6 : 0 < p6)
    (z7 : p7 = 0)
    (o8 : p8 = 1)
    (w1 : q1 = 0)
    (w3 : q3 = 0)
    (w4 : q4 = 0)
    (w5 : q5 = 0)
    (w6 : q6 = 0)
    (w7 : q7 = 0)
    : False := by
  subst o1 z7 o8 w1 w3 w4 w5 w6 w7
  have hA2 : 0 < 1 - p2 := by linarith
  have hB3 : 0 ≤ 1 - p3 := by linarith
  have hB4 : 0 ≤ 1 - p4 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hB6 : 0 ≤ 1 - p6 := by linarith
  rcases r1 with h1 | h1
  · linarith [h1]
  · rcases r2 with h2 | h2
    · obtain rfl : q2 = -p2 := by linear_combination h2
      linarith [s2, hq2]
    · obtain rfl : q2 = 1 - p2 := by linear_combination h2
      rcases r3 with h3 | h3
      · linarith [s3, hA2, h3]
      · rcases r4 with h4 | h4
        · linarith [s4, mul_nonneg ((s3).le) hq2, h3, congrArg (HMul.hMul (p2)) h3, h4]
        · rcases r5 with h5 | h5
          · linarith [s5, hB4, h3, congrArg (HMul.hMul (p2)) h3, h4, h5]
          · rcases r6 with h6 | h6
            · linarith [s6, mul_nonneg ((s5).le) hq2, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p2)) h5, h6]
            · rcases r7 with h7 | h7
              · linarith [mul_pos (hA2) (s4), congrArg (HMul.hMul (p5)) h3, congrArg (HMul.hMul (p4)) h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2 * p5)) h3, congrArg (HMul.hMul (p2 * p5)) h4, congrArg (HMul.hMul (p2 * p3)) h4, congrArg (HMul.hMul (p4)) h5, congrArg (HMul.hMul (p2^2)) h5, congrArg (HMul.hMul (p4)) h7, congrArg (HMul.hMul (p3)) h7, congrArg (HMul.hMul (p2)) h7, congrArg (HMul.hMul (p2 * p3)) h7]
              · linarith [s6, h3, congrArg (HMul.hMul (p2)) h3, congrArg (HMul.hMul (p2^2)) h3, h4, congrArg (HMul.hMul (p2)) h4, h5, congrArg (HMul.hMul (p2)) h5, h6, h7]

set_option maxHeartbeats 4000000 in
lemma t2_e {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hq1 : 0 ≤ q1) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hQ1 : q1 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (z1 : p1 = 0)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (t3 : p3 < 1)
    (z4 : p4 = 0)
    (z5 : p5 = 0)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (t7 : p7 < 1)
    (z8 : p8 = 0)
    (w2 : q2 = 0)
    (w6 : q6 = 0)
    : False := by
  subst z1 z2 z4 z5 z6 z8 w2 w6
  have hA3 : 0 < 1 - p3 := by linarith
  have hA7 : 0 < 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = 0 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = 0 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
          · obtain rfl : q5 = 1 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
        · obtain rfl : q4 = 1 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = 0 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
          · obtain rfl : q5 = 1 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
    · linarith [h2]
  · obtain rfl : q1 = 1 := by linear_combination h1
    rcases r2 with h2 | h2
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · obtain rfl : q4 = -p3 := by linear_combination h4
          linarith [s3, hq4]
        · obtain rfl : q4 = 1 - p3 := by linear_combination h4
          rcases r5 with h5 | h5
          · obtain rfl : q5 = 0 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
          · obtain rfl : q5 = 1 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
    · linarith [h2]

set_option maxHeartbeats 4000000 in
lemma t2_5 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 : ℝ}
    (hP5 : p5 ≤ 1)
    (hq1 : 0 ≤ q1) (hq3 : 0 ≤ q3) (hq5 : 0 ≤ q5)
    (hQ1 : q1 ≤ 1) (hQ3 : q3 ≤ 1) (hQ5 : q5 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (z1 : p1 = 0)
    (z2 : p2 = 0)
    (s3 : 0 < p3) (t3 : p3 < 1)
    (z4 : p4 = 0)
    (s5 : 0 < p5)
    (z6 : p6 = 0)
    (s7 : 0 < p7) (t7 : p7 < 1)
    (z8 : p8 = 0)
    (w2 : q2 = 0)
    (w4 : q4 = 0)
    (w6 : q6 = 0)
    : False := by
  subst z1 z2 z4 z6 z8 w2 w4 w6
  have hA3 : 0 < 1 - p3 := by linarith
  have hB5 : 0 ≤ 1 - p5 := by linarith
  have hA7 : 0 < 1 - p7 := by linarith
  rcases r1 with h1 | h1
  · obtain rfl : q1 = 0 := by linear_combination h1
    rcases r2 with h2 | h2
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · rcases r5 with h5 | h5
          · obtain rfl : q5 = -p5 := by linear_combination h5
            linarith [s5, hq5]
          · obtain rfl : q5 = 1 - p5 := by linear_combination h5
            rcases r6 with h6 | h6
            · linarith [mul_pos (s3) (hA3), h6]
            · linarith [hA7, s7, mul_nonneg ((hA3).le) hq3, mul_nonneg ((s3).le) (sub_nonneg.2 hQ3), h6]
        · linarith [h4]
    · linarith [h2]
  · obtain rfl : q1 = 1 := by linear_combination h1
    rcases r2 with h2 | h2
    · rcases r3 with h3 | h3
      · obtain rfl : q3 = -p3 := by linear_combination h3
        linarith [s3, hq3]
      · obtain rfl : q3 = 1 - p3 := by linear_combination h3
        rcases r4 with h4 | h4
        · linarith [s3, h4]
        · linarith [hA3, h4]
    · linarith [h2]

-- Dispatch

set_option maxHeartbeats 4000000 in
/-- Stage 2 with `P_1, P_8 ∈ {0, 1}`, not both `0`, and `0 < P_2 < 1`: every support pattern is refuted. -/
lemma disp_bot1 {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7) (hp8 : 0 ≤ p8)
    (hP1 : p1 ≤ 1) (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1) (hP8 : p8 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10) (hq11 : 0 ≤ q11) (hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ8 : q8 ≤ 1) (hQ9 : q9 ≤ 1) (hQ10 : q10 ≤ 1) (hQ11 : q11 ≤ 1) (hQ12 : q12 ≤ 1) (hQ13 : q13 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (r9 : q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 0 ∨ q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1)
    (r10 : q10 + p1 * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + p8 * q2 + q1 = 0 ∨ q10 + p1 * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + p7 * q3 + p8 * q2 + q1 = 1)
    (r11 : q11 + p1 * q10 + p2 * q9 + p3 * q8 + p4 * q7 + p5 * q6 + p6 * q5 + p7 * q4 + p8 * q3 + q2 = 0 ∨ q11 + p1 * q10 + p2 * q9 + p3 * q8 + p4 * q7 + p5 * q6 + p6 * q5 + p7 * q4 + p8 * q3 + q2 = 1)
    (r12 : q12 + p1 * q11 + p2 * q10 + p3 * q9 + p4 * q8 + p5 * q7 + p6 * q6 + p7 * q5 + p8 * q4 + q3 = 0 ∨ q12 + p1 * q11 + p2 * q10 + p3 * q9 + p4 * q8 + p5 * q7 + p6 * q6 + p7 * q5 + p8 * q4 + q3 = 1)
    (r13 : q13 + p1 * q12 + p2 * q11 + p3 * q10 + p4 * q9 + p5 * q8 + p6 * q7 + p7 * q6 + p8 * q5 + q4 = 0 ∨ q13 + p1 * q12 + p2 * q11 + p3 * q10 + p4 * q9 + p5 * q8 + p6 * q7 + p7 * q6 + p8 * q5 + q4 = 1)
    (h1 : p1 = 0 ∨ p1 = 1) (h8 : p8 = 0 ∨ p8 = 1) (hx : p1 = 0 → p8 = 1) (s2 : 0 < p2) (t2 : p2 < 1) :
    (p1 = 0 ∧ p3 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p4 < 1) ∨
    (p1 = 0 ∧ p3 = 0 ∧ p5 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ 0 < p6 ∧ p6 < 1) := by
  have m1 : p1 * q1 = 0 := by
    rcases h1 with h | h
    · rw [h, zero_mul]
    · have : q1 = 0 := by rcases r1 with e | e <;> linarith
      rw [this, mul_zero]
  have hq2e : q2 = 1 - p2 := by rcases r2 with e | e <;> linarith
  have hq2p : 0 < q2 := by linarith
  have n1 : 0 ≤ p1 * q8 := mul_nonneg hp1 hq8
  have n2 : 0 ≤ p2 * q7 := mul_nonneg hp2 hq7
  have n3 : 0 ≤ p3 * q6 := mul_nonneg hp3 hq6
  have n4 : 0 ≤ p4 * q5 := mul_nonneg hp4 hq5
  have n5 : 0 ≤ p5 * q4 := mul_nonneg hp5 hq4
  have n6 : 0 ≤ p6 * q3 := mul_nonneg hp6 hq3
  have n7 : 0 ≤ p7 * q2 := mul_nonneg hp7 hq2
  have n8 : 0 ≤ p8 * q1 := mul_nonneg hp8 hq1
  have t9 : q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1 := by rcases r9 with h | h <;> linarith
  have hz9 : q9 = 0 := by linarith
  have m1' : p1 * q8 = 0 := by linarith
  have m2' : p2 * q7 = 0 := by linarith
  have m3' : p3 * q6 = 0 := by linarith
  have m4' : p4 * q5 = 0 := by linarith
  have m5' : p5 * q4 = 0 := by linarith
  have m6' : p6 * q3 = 0 := by linarith
  have m7' : p7 * q2 = 0 := by linarith
  have m8' : p8 * q1 = 0 := by linarith
  have hz7 : q7 = 0 := (mul_eq_zero.mp m2').resolve_left s2.ne'
  have hzp7 : p7 = 0 := (mul_eq_zero.mp m7').resolve_right hq2p.ne'
  have hw1 : p1 = 1 → q8 = 0 := fun o => by rw [o, one_mul] at m1'; exact m1'
  have hw8 : p8 = 1 → q1 = 0 := fun o => by rw [o, one_mul] at m8'; exact m8'
  have hw3 : 0 < p3 → q6 = 0 := fun s => (mul_eq_zero.mp m3').resolve_left s.ne'
  have hw4 : 0 < p4 → q5 = 0 := fun s => (mul_eq_zero.mp m4').resolve_left s.ne'
  have hw5 : 0 < p5 → q4 = 0 := fun s => (mul_eq_zero.mp m5').resolve_left s.ne'
  have hw6 : 0 < p6 → q3 = 0 := fun s => (mul_eq_zero.mp m6').resolve_left s.ne'
  rcases h1 with z1 | o1
  · have o8 : p8 = 1 := hx z1
    rcases hp3.eq_or_lt with z3 | s3 <;> rcases hp4.eq_or_lt with z4 | s4 <;>
      rcases hp5.eq_or_lt with z5 | s5 <;> rcases hp6.eq_or_lt with z6 | s6
    · exact (b2_01_e hq2 hq3 hq4 hq5 hq6 hq8 hQ2 hQ3 hQ4 hQ5 hQ6 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 z3.symm z4.symm z5.symm z6.symm hzp7 o8 (hw8 o8) hz7).elim
    · exact (b2_01_6 hP6 hq2 hq4 hq5 hq6 hq8 hQ2 hQ4 hQ5 hQ6 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 z3.symm z4.symm z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) hz7).elim
    · exact (b2_01_5 hP5 hq2 hq3 hQ2 hQ3 r1 r2 r3 r4 z1 s2 t2 z3.symm z4.symm s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5)).elim
    · exact (b2_01_56 hP5 hP6 hq2 hQ2 r1 r2 r3 r4 z1 s2 t2 z3.symm z4.symm s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5)).elim
    · exact (b2_01_4 hP4 hq2 hq3 hq4 hq6 hq8 hQ2 hQ3 hQ4 hQ6 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 z3.symm s4 z5.symm z6.symm hzp7 o8 (hw8 o8) (hw4 s4) hz7).elim
    · exact (b2_01_46 hP4 hP6 hq2 hq4 hq6 hq8 hQ2 hQ4 hQ6 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 z3.symm s4 z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw4 s4) hz7).elim
    · exact (b2_01_45 hP4 hP5 hq2 hq3 hq6 hq8 hQ2 hQ3 hQ6 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 z3.symm s4 s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5) (hw4 s4) hz7).elim
    · exact (b2_01_456 hP4 hP5 hP6 hq2 hq6 hQ2 hQ6 r1 r2 r3 r4 r5 r6 r7 z1 s2 t2 z3.symm s4 s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5) (hw4 s4) hz7).elim
    · exact (b2_01_3 hP3 hq2 hq3 hq4 hq5 hq8 hQ2 hQ3 hQ4 hQ5 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 s3 z4.symm z5.symm z6.symm hzp7 o8 (hw8 o8) (hw3 s3) hz7).elim
    · exact (b2_01_36 hP3 hP6 hq2 hq4 hq5 hq8 hQ2 hQ4 hQ5 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 s3 z4.symm z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw3 s3) hz7).elim
    · exact (b2_01_35 hP3 hP5 hq2 hq3 hQ2 hQ3 r1 r2 r3 r4 z1 s2 t2 s3 z4.symm s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5)).elim
    · exact (b2_01_356 hP3 hP5 hP6 hq2 hQ2 r1 r2 r3 r4 z1 s2 t2 s3 z4.symm s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5)).elim
    · exact (b2_01_34 hP3 hP4 hq2 hq3 hq4 hQ2 hQ3 hQ4 r1 r2 r3 r4 r5 z1 s2 t2 s3 s4 z5.symm z6.symm hzp7 o8 (hw8 o8) (hw4 s4)).elim
    · exact (b2_01_346 hP3 hP4 hP6 hq2 hq4 hQ2 hQ4 r1 r2 r3 r4 r5 z1 s2 t2 s3 s4 z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw4 s4)).elim
    · exact (b2_01_345 hP3 hP4 hP5 hq2 hq3 hq8 hQ2 hQ3 hQ8 r1 r2 r3 r4 r5 r6 r7 r8 z1 s2 t2 s3 s4 s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5) (hw4 s4) (hw3 s3) hz7).elim
    · exact (b2_01_3456 hP3 hP4 hP5 hP6 hq2 hQ2 r1 r2 r3 r4 r5 r6 r7 z1 s2 t2 s3 s4 s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5) (hw4 s4) (hw3 s3) hz7).elim
  rcases h8 with z8 | o8 <;>
    rcases hp3.eq_or_lt with z3 | s3 <;> rcases hp4.eq_or_lt with z4 | s4 <;>
    rcases hp5.eq_or_lt with z5 | s5 <;> rcases hp6.eq_or_lt with z6 | s6
  · exact (b2_10_e hq1 hq2 hq3 hq4 hq5 hq6 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 z3.symm z4.symm z5.symm z6.symm hzp7 z8 hz7).elim
  · exact (b2_10_6 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 o1 s2 t2 z3.symm z4.symm z5.symm s6 hzp7 z8 (hw6 s6)).elim
  · exact (b2_10_5 hP5 hq1 hq2 hq3 hQ1 hQ2 hQ3 r1 r2 r3 r4 o1 s2 t2 z3.symm z4.symm s5 z6.symm hzp7 z8 (hw5 s5)).elim
  · exact (b2_10_56 hP5 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 o1 s2 t2 z3.symm z4.symm s5 s6 hzp7 z8 (hw6 s6)).elim
  · exact (b2_10_4 hP4 hq1 hq2 hq3 hq4 hQ1 hQ2 hQ3 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 z3.symm s4 z5.symm z6.symm hzp7 z8 (hw4 s4)).elim
  · exact (b2_10_46 hP4 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 o1 s2 t2 z3.symm s4 z5.symm s6 hzp7 z8 (hw6 s6)).elim
  · exact (b2_10_45 hP4 hP5 hq1 hq2 hq3 hq6 hQ1 hQ2 hQ3 hQ6 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 z3.symm s4 s5 z6.symm hzp7 z8 (hw5 s5) (hw4 s4) hz7).elim
  · exact (b2_10_456 hP4 hP5 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 o1 s2 t2 z3.symm s4 s5 s6 hzp7 z8 (hw6 s6)).elim
  · exact (b2_10_3 hP3 hq1 hq2 hq3 hq4 hq5 hQ1 hQ2 hQ3 hQ4 hQ5 r1 r2 r3 r4 r5 r6 o1 s2 t2 s3 z4.symm z5.symm z6.symm hzp7 z8 (hw3 s3)).elim
  · exact (b2_10_36 hP3 hP6 hq1 hq2 hq4 hq5 hQ1 hQ2 hQ4 hQ5 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 s3 z4.symm z5.symm s6 hzp7 z8 (hw6 s6) (hw3 s3) hz7).elim
  · exact (b2_10_35 hP3 hP5 hq1 hq2 hq3 hQ1 hQ2 hQ3 r1 r2 r3 r4 o1 s2 t2 s3 z4.symm s5 z6.symm hzp7 z8 (hw5 s5)).elim
  · exact (b2_10_356 hP3 hP5 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 r4 o1 s2 t2 s3 z4.symm s5 s6 hzp7 z8 (hw6 s6) (hw5 s5)).elim
  · exact (b2_10_34 hP3 hP4 hq1 hq2 hq3 hq4 hQ1 hQ2 hQ3 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 s3 s4 z5.symm z6.symm hzp7 z8 (hw4 s4)).elim
  · exact (b2_10_346 hP3 hP4 hP6 hq1 hq2 hq4 hQ1 hQ2 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 s3 s4 z5.symm s6 hzp7 z8 (hw6 s6) (hw4 s4)).elim
  · exact (b2_10_345 hP3 hP4 hP5 hq1 hq2 hq3 hQ1 hQ2 hQ3 r1 r2 r3 r4 r5 r6 o1 s2 t2 s3 s4 s5 z6.symm hzp7 z8 (hw5 s5) (hw4 s4) (hw3 s3)).elim
  · exact (b2_10_3456 hP3 hP4 hP5 hP6 hq1 hq2 hQ1 hQ2 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 s3 s4 s5 s6 hzp7 z8 (hw6 s6) (hw5 s5) (hw4 s4) (hw3 s3) hz7).elim
  · exact (b2_11_e hq2 hq3 hq4 hq5 hq6 hQ2 hQ3 hQ4 hQ5 hQ6 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 z3.symm z4.symm z5.symm z6.symm hzp7 o8 (hw8 o8) hz7).elim
  · exact (b2_11_6 hP6 hq2 hQ2 r1 r2 r3 o1 s2 t2 z3.symm z4.symm z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6)).elim
  · exact (b2_11_5 hP5 hq2 hq3 hQ2 hQ3 r1 r2 r3 r4 o1 s2 t2 z3.symm z4.symm s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5)).elim
  · exact (b2_11_56 hP5 hP6 hq2 hQ2 r1 r2 r3 o1 s2 t2 z3.symm z4.symm s5 s6 hzp7 o8 (hw8 o8) (hw6 s6)).elim
  · exact (b2_11_4 hP4 hq2 hq3 hq4 hQ2 hQ3 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 z3.symm s4 z5.symm z6.symm hzp7 o8 (hw8 o8) (hw4 s4)).elim
  · exact (b2_11_46 hP4 hP6 hq2 hQ2 r1 r2 r3 o1 s2 t2 z3.symm s4 z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6)).elim
  · exact (b2_11_45 hP4 hP5 hq2 hq3 hq6 hQ2 hQ3 hQ6 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 z3.symm s4 s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5) (hw4 s4) hz7).elim
  · exact (b2_11_456 hP4 hP5 hP6 hq2 hQ2 r1 r2 r3 o1 s2 t2 z3.symm s4 s5 s6 hzp7 o8 (hw8 o8) (hw6 s6)).elim
  · exact (b2_11_3 hP3 hq2 hq3 hq4 hq5 hQ2 hQ3 hQ4 hQ5 r1 r2 r3 r4 r5 r6 o1 s2 t2 s3 z4.symm z5.symm z6.symm hzp7 o8 (hw8 o8) (hw3 s3)).elim
  · exact (b2_11_36 hP3 hP6 hq2 hq4 hq5 hQ2 hQ4 hQ5 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 s3 z4.symm z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw3 s3) hz7).elim
  · exact (b2_11_35 hP3 hP5 hq2 hq3 hQ2 hQ3 r1 r2 r3 r4 o1 s2 t2 s3 z4.symm s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5)).elim
  · exact (b2_11_356 hP3 hP5 hP6 hq2 hQ2 r1 r2 r3 r4 o1 s2 t2 s3 z4.symm s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5)).elim
  · exact (b2_11_34 hP3 hP4 hq2 hq3 hq4 hQ2 hQ3 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 s3 s4 z5.symm z6.symm hzp7 o8 (hw8 o8) (hw4 s4)).elim
  · exact (b2_11_346 hP3 hP4 hP6 hq2 hq4 hQ2 hQ4 r1 r2 r3 r4 r5 o1 s2 t2 s3 s4 z5.symm s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw4 s4)).elim
  · exact (b2_11_345 hP3 hP4 hP5 hq2 hq3 hQ2 hQ3 r1 r2 r3 r4 r5 r6 o1 s2 t2 s3 s4 s5 z6.symm hzp7 o8 (hw8 o8) (hw5 s5) (hw4 s4) (hw3 s3)).elim
  · exact (b2_11_3456 hP3 hP4 hP5 hP6 hq2 hQ2 r1 r2 r3 r4 r5 r6 r7 o1 s2 t2 s3 s4 s5 s6 hzp7 o8 (hw8 o8) (hw6 s6) (hw5 s5) (hw4 s4) (hw3 s3) hz7).elim

set_option maxHeartbeats 4000000 in
/-- The case left by `disp_bot` with `0 < P_6 < 1`, seen from the other end: for the reversed
pair, `P_3, P_7 ∈ (0, 1)` and `P_1 = P_2 = P_4 = P_6 = P_8 = 0` is impossible. -/
lemma disp_top {p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7) (hp8 : 0 ≤ p8)
    (hP1 : p1 ≤ 1) (hP2 : p2 ≤ 1) (hP3 : p3 ≤ 1) (hP4 : p4 ≤ 1) (hP5 : p5 ≤ 1) (hP6 : p6 ≤ 1) (hP7 : p7 ≤ 1) (hP8 : p8 ≤ 1)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9)
    (hQ1 : q1 ≤ 1) (hQ2 : q2 ≤ 1) (hQ3 : q3 ≤ 1) (hQ4 : q4 ≤ 1) (hQ5 : q5 ≤ 1) (hQ6 : q6 ≤ 1) (hQ7 : q7 ≤ 1) (hQ8 : q8 ≤ 1) (hQ9 : q9 ≤ 1)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨ q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨ q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨ q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 0 ∨ q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + p8 = 1)
    (r9 : q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 0 ∨ q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1)
    (z1 : p1 = 0) (z2 : p2 = 0) (z4 : p4 = 0) (z6 : p6 = 0) (z8 : p8 = 0)
    (s3 : 0 < p3) (t3 : p3 < 1) (s7 : 0 < p7) (t7 : p7 < 1) : False := by
  have n1 : 0 ≤ p1 * q8 := mul_nonneg hp1 hq8
  have n2 : 0 ≤ p2 * q7 := mul_nonneg hp2 hq7
  have n3 : 0 ≤ p3 * q6 := mul_nonneg hp3 hq6
  have n4 : 0 ≤ p4 * q5 := mul_nonneg hp4 hq5
  have n5 : 0 ≤ p5 * q4 := mul_nonneg hp5 hq4
  have n6 : 0 ≤ p6 * q3 := mul_nonneg hp6 hq3
  have n7 : 0 ≤ p7 * q2 := mul_nonneg hp7 hq2
  have n8 : 0 ≤ p8 * q1 := mul_nonneg hp8 hq1
  have t9 : q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + p8 * q1 + 1 = 1 := by rcases r9 with h | h <;> linarith
  have m3' : p3 * q6 = 0 := by linarith
  have m5' : p5 * q4 = 0 := by linarith
  have m7' : p7 * q2 = 0 := by linarith
  have w6 : q6 = 0 := (mul_eq_zero.mp m3').resolve_left s3.ne'
  have w2 : q2 = 0 := (mul_eq_zero.mp m7').resolve_left s7.ne'
  rcases hp5.eq_or_lt with z5 | s5
  · exact t2_e hq1 hq3 hq4 hq5 hQ1 hQ3 hQ4 hQ5 r1 r2 r3 r4 r5 r6 z1 z2 s3 t3 z4 z5.symm z6 s7 t7 z8 w2 w6
  · exact t2_5 hP5 hq1 hq3 hq5 hQ1 hQ3 hQ5 r1 r2 r3 r4 r5 r6 z1 z2 s3 t3 z4 s5 z6 s7 t7 z8 w2 ((mul_eq_zero.mp m5').resolve_left s5.ne') w6

lemma c12 (P Q : ℝ[X]) :
    (P * Q).coeff 12 = P.coeff 0 * Q.coeff 12 + P.coeff 1 * Q.coeff 11 + P.coeff 2 * Q.coeff 10 +
      P.coeff 3 * Q.coeff 9 + P.coeff 4 * Q.coeff 8 + P.coeff 5 * Q.coeff 7 +
      P.coeff 6 * Q.coeff 6 + P.coeff 7 * Q.coeff 5 + P.coeff 8 * Q.coeff 4 +
      P.coeff 9 * Q.coeff 3 + P.coeff 10 * Q.coeff 2 + P.coeff 11 * Q.coeff 1 +
      P.coeff 12 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- The coefficient equations `R_1, ..., R_13` for `deg P = 9`. -/
lemma nine_eqs {P Q : ℝ[X]} (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 9) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) :
    (Q.coeff 1 + P.coeff 1 = 0 ∨
      Q.coeff 1 + P.coeff 1 = 1) ∧
    (Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 0 ∨
      Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 1) ∧
    (Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 0 ∨
      Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 1) ∧
    (Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 + P.coeff 4 = 0 ∨
      Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 + P.coeff 4 = 1) ∧
    (Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + P.coeff 5 = 0 ∨
      Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 + P.coeff 4 * Q.coeff 1 + P.coeff 5 = 1) ∧
    (Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 0 ∨
      Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 + P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 1) ∧
    (Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + P.coeff 7 = 0 ∨
      Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 + P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + P.coeff 7 = 1) ∧
    (Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 + P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + P.coeff 7 * Q.coeff 1 + P.coeff 8 = 0 ∨
      Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 + P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + P.coeff 7 * Q.coeff 1 + P.coeff 8 = 1) ∧
    (Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + P.coeff 7 * Q.coeff 2 + P.coeff 8 * Q.coeff 1 + 1 = 0 ∨
      Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + P.coeff 7 * Q.coeff 2 + P.coeff 8 * Q.coeff 1 + 1 = 1) ∧
    (Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 + P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + P.coeff 7 * Q.coeff 3 + P.coeff 8 * Q.coeff 2 + Q.coeff 1 = 0 ∨
      Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 + P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + P.coeff 7 * Q.coeff 3 + P.coeff 8 * Q.coeff 2 + Q.coeff 1 = 1) ∧
    (Q.coeff 11 + P.coeff 1 * Q.coeff 10 + P.coeff 2 * Q.coeff 9 + P.coeff 3 * Q.coeff 8 + P.coeff 4 * Q.coeff 7 + P.coeff 5 * Q.coeff 6 + P.coeff 6 * Q.coeff 5 + P.coeff 7 * Q.coeff 4 + P.coeff 8 * Q.coeff 3 + Q.coeff 2 = 0 ∨
      Q.coeff 11 + P.coeff 1 * Q.coeff 10 + P.coeff 2 * Q.coeff 9 + P.coeff 3 * Q.coeff 8 + P.coeff 4 * Q.coeff 7 + P.coeff 5 * Q.coeff 6 + P.coeff 6 * Q.coeff 5 + P.coeff 7 * Q.coeff 4 + P.coeff 8 * Q.coeff 3 + Q.coeff 2 = 1) ∧
    (Q.coeff 12 + P.coeff 1 * Q.coeff 11 + P.coeff 2 * Q.coeff 10 + P.coeff 3 * Q.coeff 9 + P.coeff 4 * Q.coeff 8 + P.coeff 5 * Q.coeff 7 + P.coeff 6 * Q.coeff 6 + P.coeff 7 * Q.coeff 5 + P.coeff 8 * Q.coeff 4 + Q.coeff 3 = 0 ∨
      Q.coeff 12 + P.coeff 1 * Q.coeff 11 + P.coeff 2 * Q.coeff 10 + P.coeff 3 * Q.coeff 9 + P.coeff 4 * Q.coeff 8 + P.coeff 5 * Q.coeff 7 + P.coeff 6 * Q.coeff 6 + P.coeff 7 * Q.coeff 5 + P.coeff 8 * Q.coeff 4 + Q.coeff 3 = 1) ∧
    (Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 + P.coeff 3 * Q.coeff 10 + P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 + P.coeff 6 * Q.coeff 7 + P.coeff 7 * Q.coeff 6 + P.coeff 8 * Q.coeff 5 + Q.coeff 4 = 0 ∨
      Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 + P.coeff 3 * Q.coeff 10 + P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 + P.coeff 6 * Q.coeff 7 + P.coeff 7 * Q.coeff 6 + P.coeff 8 * Q.coeff 5 + Q.coeff 4 = 1) := by
  have hp9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  have hp10 : P.coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hR 1; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 2; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c2, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 3; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c3, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 4; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c4, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 5; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c5, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 6; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c6, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 7; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c7, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 8; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c8, hp0, hq0] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 9; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c9, hp0, hq0, hp9] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 10; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c10, hp0, hq0, hp9, hp10] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 11; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c11, hp0, hq0, hp9, hp10, hp11] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 12; rw [c12, hp0, hq0, hp9, hp10, hp11, hp12] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 13; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c13, hp0, hq0, hp9, hp10, hp11, hp12, hp13] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e

/-- Degree 9 with `P_1, P_2, P_7, P_8` all already known to be `0` or `1`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 9 → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    (P.coeff 1 = 0 ∨ P.coeff 1 = 1) → (P.coeff 8 = 0 ∨ P.coeff 8 = 1) →
    (P.coeff 2 = 0 ∨ P.coeff 2 = 1) → (P.coeff 7 = 0 ∨ P.coeff 7 = 1) →
    IsZeroOne P

/-- The degree-9 trinomial family `1 + b x^2 + x^9`, `0 < b < 1`: with a monic nonnegative
cofactor (constant term `1`, degree above `9`) the product is never a `0, 1` polynomial with a
zero coefficient below its degree. -/
def H2 : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 →
    9 < Q.natDegree → IsZeroOne ((1 + C b * X ^ 2 + X ^ 9) * Q) →
    (∃ k < ((1 + C b * X ^ 2 + X ^ 9) * Q).natDegree,
      ((1 + C b * X ^ 2 + X ^ 9) * Q).coeff k = 0) → False

/-- The degree-9 family `1 + a x^2 + b x^4 + x^9`, `0 < a, b < 1`: with a monic nonnegative
cofactor (constant term `1`, degree above `9`) the product is never a `0, 1` polynomial with a
zero coefficient below its degree. -/
def H3 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) →
    Q.coeff 0 = 1 → 9 < Q.natDegree → IsZeroOne ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9) * Q) →
    (∃ k < ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9) * Q).natDegree,
      ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9) * Q).coeff k = 0) → False

/-- Degree 9 with `P_1 = P_8 = 0` and `0 < P_2 < 1`: `P` is `1 + a x^2 + b x^4 + x^9` with `b < 1`,
or `0 < P_6 < 1` with `P_3 = P_5 = P_7 = P_8 = 0` (the coefficient level of the support patterns). -/
def H4 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 9 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) →
    P.coeff 1 = 0 → P.coeff 8 = 0 → 0 < P.coeff 2 → P.coeff 2 < 1 →
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0 ∧ P.coeff 7 = 0 ∧ P.coeff 8 = 0 ∧ P.coeff 4 < 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 7 = 0 ∧ P.coeff 8 = 0 ∧ 0 < P.coeff 6 ∧ P.coeff 6 < 1)

/-- `disp_bot1` on polynomials; the case `P_1 = P_8 = 0` is `H4`. -/
lemma nine_bot (h4 : H4) {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (hd : P.natDegree = 9)
    (h1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (h8 : P.coeff 8 = 0 ∨ P.coeff 8 = 1)
    (s2 : 0 < P.coeff 2) (t2 : P.coeff 2 < 1) :
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0 ∧ P.coeff 7 = 0 ∧ P.coeff 8 = 0 ∧ P.coeff 4 < 1) ∨
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 7 = 0 ∧ P.coeff 8 = 0 ∧ 0 < P.coeff 6 ∧ P.coeff 6 < 1) := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  by_cases hx : P.coeff 1 = 0 → P.coeff 8 = 1
  swap
  · obtain ⟨z1, n8⟩ := _root_.not_imp.mp hx
    exact h4 P Q hP hQ hp hq hp0 hq0 hd hR z1 (h8.resolve_right n8) s2 t2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := nine_eqs hP hp0 hq0 hd hR
  exact disp_bot1 (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7) (hp 8) (hP1 1) (hP1 2) (hP1 3) (hP1 4) (hP1 5) (hP1 6) (hP1 7) (hP1 8)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9) (hq 10) (hq 11) (hq 12) (hq 13)
      (hQ1 1) (hQ1 2) (hQ1 3) (hQ1 4) (hQ1 5) (hQ1 6) (hQ1 7) (hQ1 8) (hQ1 9) (hQ1 10) (hQ1 11) (hQ1 12) (hQ1 13)
      e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 h1 h8 hx s2 t2

/-- `disp_top` on polynomials. -/
lemma nine_top {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (hd : P.natDegree = 9)
    (z1 : P.coeff 1 = 0) (z2 : P.coeff 2 = 0) (z4 : P.coeff 4 = 0) (z6 : P.coeff 6 = 0)
    (z8 : P.coeff 8 = 0) (s3 : 0 < P.coeff 3) (t3 : P.coeff 3 < 1) (s7 : 0 < P.coeff 7)
    (t7 : P.coeff 7 < 1) : False := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -, -, -, -⟩ := nine_eqs hP hp0 hq0 hd hR
  exact disp_top (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7) (hp 8) (hP1 1) (hP1 2) (hP1 3) (hP1 4) (hP1 5) (hP1 6) (hP1 7) (hP1 8)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9)
      (hQ1 1) (hQ1 2) (hQ1 3) (hQ1 4) (hQ1 5) (hQ1 6) (hQ1 7) (hQ1 8) (hQ1 9)
      e1 e2 e3 e4 e5 e6 e7 e8 e9 z1 z2 z4 z6 z8 s3 t3 s7 t7

lemma eq_nine_tri {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 9) (hp0 : P.coeff 0 = 1)
    (e1 : P.coeff 1 = 0) (e3 : P.coeff 3 = 0) (e4 : P.coeff 4 = 0) (e5 : P.coeff 5 = 0)
    (e6 : P.coeff 6 = 0) (e7 : P.coeff 7 = 0) (e8 : P.coeff 8 = 0) :
    P = 1 + C (P.coeff 2) * X ^ 2 + X ^ 9 := by
  have hp9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  rcases Nat.lt_or_ge 9 n with hn | hn
  · have h0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    have a0 : n ≠ 0 := by omega
    have a2 : n ≠ 2 := by omega
    have a9 : n ≠ 9 := by omega
    simp [coeff_one, coeff_X_pow, a0, a2, a9]
  · interval_cases n <;> simp [coeff_one, coeff_X_pow, hp0, e1, e3, e4, e5, e6, e7, e8, hp9]

lemma eq_nine_quad {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 9) (hp0 : P.coeff 0 = 1)
    (e1 : P.coeff 1 = 0) (e3 : P.coeff 3 = 0) (e5 : P.coeff 5 = 0)
    (e6 : P.coeff 6 = 0) (e7 : P.coeff 7 = 0) (e8 : P.coeff 8 = 0) :
    P = 1 + C (P.coeff 2) * X ^ 2 + C (P.coeff 4) * X ^ 4 + X ^ 9 := by
  have hp9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  rcases Nat.lt_or_ge 9 n with hn | hn
  · have h0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    have a0 : n ≠ 0 := by omega
    have a2 : n ≠ 2 := by omega
    have a4 : n ≠ 4 := by omega
    have a9 : n ≠ 9 := by omega
    simp [coeff_one, coeff_X_pow, a0, a2, a4, a9]
  · interval_cases n <;> simp [coeff_one, coeff_X_pow, hp0, e1, e3, e5, e6, e7, e8, hp9]

/-- With `P_1, P_8 ∈ {0, 1}`, `P_2` is `0` or `1`, given `H2`, `H3` and `H4`. -/
lemma nine_p2 (h2 : H2) (h3 : H3) (h4 : H4) {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : P.natDegree = 9) (hdQ : 9 < Q.natDegree)
    (hgap : ∃ k < (P * Q).natDegree, (P * Q).coeff k = 0)
    (hz1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (hz8 : P.coeff 8 = 0 ∨ P.coeff 8 = 1) :
    P.coeff 2 = 0 ∨ P.coeff 2 = 1 := by
  by_contra hne
  rw [not_or] at hne
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have s2 : 0 < P.coeff 2 := lt_of_le_of_ne (hp 2) (Ne.symm hne.1)
  have t2 : P.coeff 2 < 1 := lt_of_le_of_ne (hP1 2) hne.2
  have hRzo := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff (P * Q)).mpr hR
  rcases nine_bot h4 hP hQ hp hq hp0 hq0 hR hd hz1 hz8 s2 t2 with
    ⟨e1, e3, e5, e6, e7, e8, u4⟩ | ⟨e1, e3, e5, e7, e8, s6, u6⟩
  · rcases (hp 4).eq_or_lt with e4 | s4
    · have heq := eq_nine_tri hP hd hp0 e1 e3 e4.symm e5 e6 e7 e8
      exact h2 (P.coeff 2) s2 t2 Q hQ hq hq0 hdQ (by rw [← heq]; exact hRzo)
        (by rw [← heq]; exact hgap)
    · have heq := eq_nine_quad hP hd hp0 e1 e3 e5 e6 e7 e8
      exact h3 (P.coeff 2) (P.coeff 4) s2 t2 s4 u4 Q hQ hq hq0 hdQ (by rw [← heq]; exact hRzo)
        (by rw [← heq]; exact hgap)
  · obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
    obtain ⟨hQr, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
    have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
    have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
    have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
        (P.reverse * Q.reverse).coeff n = 1 := by
      intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR _
    have hdr9 : P.reverse.natDegree = 9 := by rw [hdr, hd]
    have rc1 : P.reverse.coeff 1 = P.coeff 8 := by rw [hcr 1 (by omega), hd]
    have rc2 : P.reverse.coeff 2 = P.coeff 7 := by rw [hcr 2 (by omega), hd]
    have rc3 : P.reverse.coeff 3 = P.coeff 6 := by rw [hcr 3 (by omega), hd]
    have rc4 : P.reverse.coeff 4 = P.coeff 5 := by rw [hcr 4 (by omega), hd]
    have rc6 : P.reverse.coeff 6 = P.coeff 3 := by rw [hcr 6 (by omega), hd]
    have rc7 : P.reverse.coeff 7 = P.coeff 2 := by rw [hcr 7 (by omega), hd]
    have rc8 : P.reverse.coeff 8 = P.coeff 1 := by rw [hcr 8 (by omega), hd]
    exact nine_top hPr hQr hpr hqr hpr0 hqr0 hRr hdr9 (by rw [rc1]; exact e8) (by rw [rc2]; exact e7)
      (by rw [rc4]; exact e5) (by rw [rc6]; exact e3) (by rw [rc8]; exact e1)
      (by rw [rc3]; exact s6) (by rw [rc3]; exact u6) (by rw [rc7]; exact s2) (by rw [rc7]; exact t2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 P Q hP hQ hp hq hp0 hq0 hd hlt hR hgap hPpal hQpal htrinom hz1 hz8
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  have hdQ : 9 < Q.natDegree := by omega
  have hz2 := nine_p2 h2 h3 h4 hP hQ hp hq hp0 hq0 hR' hd hdQ hgap hz1 hz8
  have hz7 : P.coeff 7 = 0 ∨ P.coeff 7 = 1 := by
    have hPQ0 : (P * Q).coeff 0 = 1 := by rw [mul_coeff_zero, hp0, hq0, one_mul]
    obtain ⟨-, -, hdPQ, hcPQ⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts (hP.mul hQ) hPQ0
    have hgapr : ∃ k < (P.reverse * Q.reverse).natDegree, (P.reverse * Q.reverse).coeff k = 0 := by
      obtain ⟨k, hk, hk0⟩ := hgap
      have hkpos : k ≠ 0 := by intro h; rw [h, hPQ0] at hk0; exact one_ne_zero hk0
      refine ⟨(P * Q).natDegree - k, ?_, ?_⟩
      · rw [← reverse_mul_of_domain, hdPQ]; omega
      · rw [← reverse_mul_of_domain, hcPQ _ (by omega)]
        rw [show (P * Q).natDegree - ((P * Q).natDegree - k) = k by omega]
        exact hk0
    obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
    obtain ⟨hQr, hqr0, hdqr, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
    have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
    have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
    have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨
        (P.reverse * Q.reverse).coeff n = 1 := by
      intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR' _
    have hdr9 : P.reverse.natDegree = 9 := by rw [hdr, hd]
    have rc1 : P.reverse.coeff 1 = P.coeff 8 := by rw [hcr 1 (by omega), hd]
    have rc2 : P.reverse.coeff 2 = P.coeff 7 := by rw [hcr 2 (by omega), hd]
    have rc8 : P.reverse.coeff 8 = P.coeff 1 := by rw [hcr 8 (by omega), hd]
    rw [← rc2]
    exact nine_p2 h2 h3 h4 hPr hQr hpr hqr hpr0 hqr0 hRr hdr9 (by rw [hdqr]; exact hdQ) hgapr
      (by rw [rc1]; exact hz8) (by rw [rc8]; exact hz1)
  exact h1 P Q hP hQ hp hq hp0 hq0 hd hlt hR hgap hPpal hQpal htrinom hz1 hz8 hz2 hz7

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
