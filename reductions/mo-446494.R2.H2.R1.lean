import OMAReductions.R_mo_446494_R2
import Mathlib

/-!
# MO 446494, step `mo-446494.R2.H2`: the case of degree at most 12, and a split by degree

`main` proves the claim of `mo-446494.R2.H2` outright when every `α i` has degree at most `12`
(`degreeTwelve`, which needs no hypothesis on the denominators). What is left is split by the
largest degree: `H1` is degree `13 … 26`, `H2` is degree `≥ 27`. Both remain open.

Proof of `degreeTwelve`. Suppose `3 ∤ P`.
0. Replace `α_i(x)` by `α_i(P⁵ x + (4 − Q) P⁵)`. This keeps the values integral and the degree, and
   turns `(P, Q)` into `(P⁶, P (4 − Q) P⁵ + Q) ≡ (1, 4) (mod 9)`. So assume `P ≡ 1`, `Q ≡ 4 (mod 9)`
   (`coreTwelve`).
1. Let `n_ij = Δʲ α_i(0) ∈ ℤ` (`j ≤ 12`), so `α_i(z) = ∑_j C(z, j) n_ij` (`extrap12`, `perPoly12`).
2. For `x = −1, 0, 1, 2` and `k = 0, 1, 2` the value `P (x + 9k) + Q` is `3, 4, 5, 6 (mod 9)`. Cubes are
   `0, ±1 (mod 9)`, so each `α_i(x + 9k)` avoids one residue modulo 3 (`pt34`, `pt56`). Since
   `α_i(x + 18) − 2 α_i(x + 9) + α_i(x) ≡ 0 (mod 3)`, this forces `α_i(x + 9) ≡ α_i(x) (mod 3)`
   (`apStep`), and the four points give `3 ∣ n_i9, n_i10, n_i11, n_i12`; write `n_ij = 3 m_ij`.
3. The 27th difference of `∑ α_i³ = P x + Q` vanishes. Up to a part of degree `≤ 26` (`diff27`) it is
   the cubic form `E₂₇` in `n_i3, …, n_i12` (`e27id10`), and `E₂₇ = 81 M m_i9³ + 243 (…)` once
   `n_ij = 3 m_ij` for `j ≥ 9` (`e27sub`), with `M = 27! / (3 · 9!³) ≡ 2 (mod 3)`. Hence
   `∑ m_i9³ ≡ 0`, so `∑ m_i9 ≡ 0 (mod 3)`.
4. Differentiating at `0`: `P = ∑ α_i(0)² · 3 α_i'(0)`, where `27720 α_i'(0) = ∑_j 27720 (−1)^(j−1) n_ij / j`
   (`deriv12`) is `≡ 9240 (α_i(6) − α_i(3) + m_i9) (mod 9)`, and `α_i(0) ≡ 1 (mod 3)` (`pt4`). Summing,
   `9240 P ≡ 9240 (∑_i (α_i(6) − α_i(3)) + ∑_i m_i9) ≡ 0 (mod 9)`, because
   `∑ α_i(6) − α_i(3) ≡ ∑ α_i(6)³ − ∑ α_i(3)³ = 3 P (mod 3)`. So `3 ∣ P`: a contradiction.

Why the split at 12 and 26: from degree 13 on, `Δ⁹ α_i` has degree `≥ 4`, so its vanishing modulo 3
at the four points of step 2 no longer forces `n_i9, …, n_i12 ≡ 0`; for degree `≤ 26` the Newton
series `3 f' = ∑ 3 (−1)^(j−1) Δʲ f / j` still has denominators at most `3`, from degree 27 on the
term `j = 27` has denominator `9`. Independent machine checks of the 3-adic lifting problem
(exhaustive in degree 9, sampled in degrees 10, 11, 12) find no lift past the second level, in
agreement with `degreeTwelve` (scripts not included).
-/

namespace OMA.R_mo_446494_R2_H2_R1

open Polynomial
open scoped BigOperators

/-- The claim of `mo-446494.R2.H2` when every `α i` has degree at most `26` and some `α i` has degree
at least `13`. -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((9 : ℚ) * (α i).coeff j).den) →
    (∀ i : Fin 4, (α i).natDegree ≤ 26) →
    (∃ i : Fin 4, 13 ≤ (α i).natDegree) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

/-- The claim of `mo-446494.R2.H2` when some `α i` has degree at least `27`. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((9 : ℚ) * (α i).coeff j).den) →
    (∃ i : Fin 4, 27 ≤ (α i).natDegree) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

theorem unitNine : ∀ y : ZMod 9, y ≠ 0 → y ≠ 3 → y ≠ 6 → y ^ 6 = 1 := by decide

theorem intModNine (x r : ℤ) (h : (x : ZMod 9) = (r : ZMod 9)) : x % 9 = r % 9 := by
  have h' := (ZMod.intCast_eq_intCast_iff' x r 9).mp h
  simpa using h'

theorem sixthPow (P : ℤ) (hP : ¬ (3 : ℤ) ∣ P) : (P : ZMod 9) ^ 6 = 1 := by
  apply unitNine
  · intro h
    have := intModNine P 0 (by rw [h]; simp)
    omega
  · intro h
    have := intModNine P 3 (by rw [h]; simp)
    omega
  · intro h
    have := intModNine P 6 (by rw [h]; simp)
    omega

theorem extrap12 (f : ℚ[X]) (hf : f.natDegree ≤ 12) (z : ℚ) :
    f.eval z = 1 * ((1) * f.eval 0) + ((z)) / 1 * ((-1) * f.eval 0 + (1) * f.eval 1) + ((z) * (z - 1)) / 2 * ((1) * f.eval 0 + (-2) * f.eval 1 + (1) * f.eval 2) + ((z) * (z - 1) * (z - 2)) / 6 * ((-1) * f.eval 0 + (3) * f.eval 1 + (-3) * f.eval 2 + (1) * f.eval 3) + ((z) * (z - 1) * (z - 2) * (z - 3)) / 24 * ((1) * f.eval 0 + (-4) * f.eval 1 + (6) * f.eval 2 + (-4) * f.eval 3 + (1) * f.eval 4) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4)) / 120 * ((-1) * f.eval 0 + (5) * f.eval 1 + (-10) * f.eval 2 + (10) * f.eval 3 + (-5) * f.eval 4 + (1) * f.eval 5) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5)) / 720 * ((1) * f.eval 0 + (-6) * f.eval 1 + (15) * f.eval 2 + (-20) * f.eval 3 + (15) * f.eval 4 + (-6) * f.eval 5 + (1) * f.eval 6) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6)) / 5040 * ((-1) * f.eval 0 + (7) * f.eval 1 + (-21) * f.eval 2 + (35) * f.eval 3 + (-35) * f.eval 4 + (21) * f.eval 5 + (-7) * f.eval 6 + (1) * f.eval 7) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7)) / 40320 * ((1) * f.eval 0 + (-8) * f.eval 1 + (28) * f.eval 2 + (-56) * f.eval 3 + (70) * f.eval 4 + (-56) * f.eval 5 + (28) * f.eval 6 + (-8) * f.eval 7 + (1) * f.eval 8) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7) * (z - 8)) / 362880 * ((-1) * f.eval 0 + (9) * f.eval 1 + (-36) * f.eval 2 + (84) * f.eval 3 + (-126) * f.eval 4 + (126) * f.eval 5 + (-84) * f.eval 6 + (36) * f.eval 7 + (-9) * f.eval 8 + (1) * f.eval 9) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7) * (z - 8) * (z - 9)) / 3628800 * ((1) * f.eval 0 + (-10) * f.eval 1 + (45) * f.eval 2 + (-120) * f.eval 3 + (210) * f.eval 4 + (-252) * f.eval 5 + (210) * f.eval 6 + (-120) * f.eval 7 + (45) * f.eval 8 + (-10) * f.eval 9 + (1) * f.eval 10) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7) * (z - 8) * (z - 9) * (z - 10)) / 39916800 * ((-1) * f.eval 0 + (11) * f.eval 1 + (-55) * f.eval 2 + (165) * f.eval 3 + (-330) * f.eval 4 + (462) * f.eval 5 + (-462) * f.eval 6 + (330) * f.eval 7 + (-165) * f.eval 8 + (55) * f.eval 9 + (-11) * f.eval 10 + (1) * f.eval 11) + ((z) * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7) * (z - 8) * (z - 9) * (z - 10) * (z - 11)) / 479001600 * ((1) * f.eval 0 + (-12) * f.eval 1 + (66) * f.eval 2 + (-220) * f.eval 3 + (495) * f.eval 4 + (-792) * f.eval 5 + (924) * f.eval 6 + (-792) * f.eval 7 + (495) * f.eval 8 + (-220) * f.eval 9 + (66) * f.eval 10 + (-12) * f.eval 11 + (1) * f.eval 12) := by
  rw [as_sum_range' f 13 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eval_add, eval_monomial]
  ring

theorem deriv12 (f : ℚ[X]) (hf : f.natDegree ≤ 12) :
    27720 * (derivative f).eval 0 = (27720) * ((-1) * f.eval 0 + (1) * f.eval 1) + (-13860) * ((1) * f.eval 0 + (-2) * f.eval 1 + (1) * f.eval 2) + (9240) * ((-1) * f.eval 0 + (3) * f.eval 1 + (-3) * f.eval 2 + (1) * f.eval 3) + (-6930) * ((1) * f.eval 0 + (-4) * f.eval 1 + (6) * f.eval 2 + (-4) * f.eval 3 + (1) * f.eval 4) + (5544) * ((-1) * f.eval 0 + (5) * f.eval 1 + (-10) * f.eval 2 + (10) * f.eval 3 + (-5) * f.eval 4 + (1) * f.eval 5) + (-4620) * ((1) * f.eval 0 + (-6) * f.eval 1 + (15) * f.eval 2 + (-20) * f.eval 3 + (15) * f.eval 4 + (-6) * f.eval 5 + (1) * f.eval 6) + (3960) * ((-1) * f.eval 0 + (7) * f.eval 1 + (-21) * f.eval 2 + (35) * f.eval 3 + (-35) * f.eval 4 + (21) * f.eval 5 + (-7) * f.eval 6 + (1) * f.eval 7) + (-3465) * ((1) * f.eval 0 + (-8) * f.eval 1 + (28) * f.eval 2 + (-56) * f.eval 3 + (70) * f.eval 4 + (-56) * f.eval 5 + (28) * f.eval 6 + (-8) * f.eval 7 + (1) * f.eval 8) + (3080) * ((-1) * f.eval 0 + (9) * f.eval 1 + (-36) * f.eval 2 + (84) * f.eval 3 + (-126) * f.eval 4 + (126) * f.eval 5 + (-84) * f.eval 6 + (36) * f.eval 7 + (-9) * f.eval 8 + (1) * f.eval 9) + (-2772) * ((1) * f.eval 0 + (-10) * f.eval 1 + (45) * f.eval 2 + (-120) * f.eval 3 + (210) * f.eval 4 + (-252) * f.eval 5 + (210) * f.eval 6 + (-120) * f.eval 7 + (45) * f.eval 8 + (-10) * f.eval 9 + (1) * f.eval 10) + (2520) * ((-1) * f.eval 0 + (11) * f.eval 1 + (-55) * f.eval 2 + (165) * f.eval 3 + (-330) * f.eval 4 + (462) * f.eval 5 + (-462) * f.eval 6 + (330) * f.eval 7 + (-165) * f.eval 8 + (55) * f.eval 9 + (-11) * f.eval 10 + (1) * f.eval 11) + (-2310) * ((1) * f.eval 0 + (-12) * f.eval 1 + (66) * f.eval 2 + (-220) * f.eval 3 + (495) * f.eval 4 + (-792) * f.eval 5 + (924) * f.eval 6 + (-792) * f.eval 7 + (495) * f.eval 8 + (-220) * f.eval 9 + (66) * f.eval 10 + (-12) * f.eval 11 + (1) * f.eval 12) := by
  rw [as_sum_range' f 13 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, derivative_add,
    derivative_monomial, eval_add, eval_monomial]
  ring

set_option maxHeartbeats 4000000 in
theorem diff27 (p : ℚ[X]) (hp : p.natDegree ≤ 26) :
    (-1) * p.eval (0 : ℚ) + (27) * p.eval (1 : ℚ) + (-351) * p.eval (2 : ℚ) + (2925) * p.eval (3 : ℚ) + (-17550) * p.eval (4 : ℚ) + (80730) * p.eval (5 : ℚ) + (-296010) * p.eval (6 : ℚ) + (888030) * p.eval (7 : ℚ) + (-2220075) * p.eval (8 : ℚ) + (4686825) * p.eval (9 : ℚ) + (-8436285) * p.eval (10 : ℚ) + (13037895) * p.eval (11 : ℚ) + (-17383860) * p.eval (12 : ℚ) + (20058300) * p.eval (13 : ℚ) + (-20058300) * p.eval (14 : ℚ) + (17383860) * p.eval (15 : ℚ) + (-13037895) * p.eval (16 : ℚ) + (8436285) * p.eval (17 : ℚ) + (-4686825) * p.eval (18 : ℚ) + (2220075) * p.eval (19 : ℚ) + (-888030) * p.eval (20 : ℚ) + (296010) * p.eval (21 : ℚ) + (-80730) * p.eval (22 : ℚ) + (17550) * p.eval (23 : ℚ) + (-2925) * p.eval (24 : ℚ) + (351) * p.eval (25 : ℚ) + (-27) * p.eval (26 : ℚ) + (1) * p.eval (27 : ℚ) = 0 := by
  rw [as_sum_range' p 27 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eval_add, eval_monomial]
  ring

theorem splitSum28 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℚ) :
    (-1) * (x0 + y0) + (27) * (x1 + y1) + (-351) * (x2 + y2) + (2925) * (x3 + y3) + (-17550) * (x4 + y4) + (80730) * (x5 + y5) + (-296010) * (x6 + y6) + (888030) * (x7 + y7) + (-2220075) * (x8 + y8) + (4686825) * (x9 + y9) + (-8436285) * (x10 + y10) + (13037895) * (x11 + y11) + (-17383860) * (x12 + y12) + (20058300) * (x13 + y13) + (-20058300) * (x14 + y14) + (17383860) * (x15 + y15) + (-13037895) * (x16 + y16) + (8436285) * (x17 + y17) + (-4686825) * (x18 + y18) + (2220075) * (x19 + y19) + (-888030) * (x20 + y20) + (296010) * (x21 + y21) + (-80730) * (x22 + y22) + (17550) * (x23 + y23) + (-2925) * (x24 + y24) + (351) * (x25 + y25) + (-27) * (x26 + y26) + (1) * (x27 + y27) =
      ((-1) * x0 + (27) * x1 + (-351) * x2 + (2925) * x3 + (-17550) * x4 + (80730) * x5 + (-296010) * x6 + (888030) * x7 + (-2220075) * x8 + (4686825) * x9 + (-8436285) * x10 + (13037895) * x11 + (-17383860) * x12 + (20058300) * x13 + (-20058300) * x14 + (17383860) * x15 + (-13037895) * x16 + (8436285) * x17 + (-4686825) * x18 + (2220075) * x19 + (-888030) * x20 + (296010) * x21 + (-80730) * x22 + (17550) * x23 + (-2925) * x24 + (351) * x25 + (-27) * x26 + (1) * x27) + ((-1) * y0 + (27) * y1 + (-351) * y2 + (2925) * y3 + (-17550) * y4 + (80730) * y5 + (-296010) * y6 + (888030) * y7 + (-2220075) * y8 + (4686825) * y9 + (-8436285) * y10 + (13037895) * y11 + (-17383860) * y12 + (20058300) * y13 + (-20058300) * y14 + (17383860) * y15 + (-13037895) * y16 + (8436285) * y17 + (-4686825) * y18 + (2220075) * y19 + (-888030) * y20 + (296010) * y21 + (-80730) * y22 + (17550) * y23 + (-2925) * y24 + (351) * y25 + (-27) * y26 + (1) * y27) := by
  ring

set_option maxHeartbeats 4000000 in
theorem e27id10 (n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : ℤ) :
    (-1) * (0) ^ 3 + (27) * (0) ^ 3 + (-351) * (0) ^ 3 + (2925) * ((1) * n3) ^ 3 + (-17550) * ((4) * n3 + (1) * n4) ^ 3 + (80730) * ((10) * n3 + (5) * n4 + (1) * n5) ^ 3 + (-296010) * ((20) * n3 + (15) * n4 + (6) * n5 + (1) * n6) ^ 3 + (888030) * ((35) * n3 + (35) * n4 + (21) * n5 + (7) * n6 + (1) * n7) ^ 3 + (-2220075) * ((56) * n3 + (70) * n4 + (56) * n5 + (28) * n6 + (8) * n7 + (1) * n8) ^ 3 + (4686825) * ((84) * n3 + (126) * n4 + (126) * n5 + (84) * n6 + (36) * n7 + (9) * n8 + (1) * n9) ^ 3 + (-8436285) * ((120) * n3 + (210) * n4 + (252) * n5 + (210) * n6 + (120) * n7 + (45) * n8 + (10) * n9 + (1) * n10) ^ 3 + (13037895) * ((165) * n3 + (330) * n4 + (462) * n5 + (462) * n6 + (330) * n7 + (165) * n8 + (55) * n9 + (11) * n10 + (1) * n11) ^ 3 + (-17383860) * ((220) * n3 + (495) * n4 + (792) * n5 + (924) * n6 + (792) * n7 + (495) * n8 + (220) * n9 + (66) * n10 + (12) * n11 + (1) * n12) ^ 3 + (20058300) * ((286) * n3 + (715) * n4 + (1287) * n5 + (1716) * n6 + (1716) * n7 + (1287) * n8 + (715) * n9 + (286) * n10 + (78) * n11 + (13) * n12) ^ 3 + (-20058300) * ((364) * n3 + (1001) * n4 + (2002) * n5 + (3003) * n6 + (3432) * n7 + (3003) * n8 + (2002) * n9 + (1001) * n10 + (364) * n11 + (91) * n12) ^ 3 + (17383860) * ((455) * n3 + (1365) * n4 + (3003) * n5 + (5005) * n6 + (6435) * n7 + (6435) * n8 + (5005) * n9 + (3003) * n10 + (1365) * n11 + (455) * n12) ^ 3 + (-13037895) * ((560) * n3 + (1820) * n4 + (4368) * n5 + (8008) * n6 + (11440) * n7 + (12870) * n8 + (11440) * n9 + (8008) * n10 + (4368) * n11 + (1820) * n12) ^ 3 + (8436285) * ((680) * n3 + (2380) * n4 + (6188) * n5 + (12376) * n6 + (19448) * n7 + (24310) * n8 + (24310) * n9 + (19448) * n10 + (12376) * n11 + (6188) * n12) ^ 3 + (-4686825) * ((816) * n3 + (3060) * n4 + (8568) * n5 + (18564) * n6 + (31824) * n7 + (43758) * n8 + (48620) * n9 + (43758) * n10 + (31824) * n11 + (18564) * n12) ^ 3 + (2220075) * ((969) * n3 + (3876) * n4 + (11628) * n5 + (27132) * n6 + (50388) * n7 + (75582) * n8 + (92378) * n9 + (92378) * n10 + (75582) * n11 + (50388) * n12) ^ 3 + (-888030) * ((1140) * n3 + (4845) * n4 + (15504) * n5 + (38760) * n6 + (77520) * n7 + (125970) * n8 + (167960) * n9 + (184756) * n10 + (167960) * n11 + (125970) * n12) ^ 3 + (296010) * ((1330) * n3 + (5985) * n4 + (20349) * n5 + (54264) * n6 + (116280) * n7 + (203490) * n8 + (293930) * n9 + (352716) * n10 + (352716) * n11 + (293930) * n12) ^ 3 + (-80730) * ((1540) * n3 + (7315) * n4 + (26334) * n5 + (74613) * n6 + (170544) * n7 + (319770) * n8 + (497420) * n9 + (646646) * n10 + (705432) * n11 + (646646) * n12) ^ 3 + (17550) * ((1771) * n3 + (8855) * n4 + (33649) * n5 + (100947) * n6 + (245157) * n7 + (490314) * n8 + (817190) * n9 + (1144066) * n10 + (1352078) * n11 + (1352078) * n12) ^ 3 + (-2925) * ((2024) * n3 + (10626) * n4 + (42504) * n5 + (134596) * n6 + (346104) * n7 + (735471) * n8 + (1307504) * n9 + (1961256) * n10 + (2496144) * n11 + (2704156) * n12) ^ 3 + (351) * ((2300) * n3 + (12650) * n4 + (53130) * n5 + (177100) * n6 + (480700) * n7 + (1081575) * n8 + (2042975) * n9 + (3268760) * n10 + (4457400) * n11 + (5200300) * n12) ^ 3 + (-27) * ((2600) * n3 + (14950) * n4 + (65780) * n5 + (230230) * n6 + (657800) * n7 + (1562275) * n8 + (3124550) * n9 + (5311735) * n10 + (7726160) * n11 + (9657700) * n12) ^ 3 + (1) * ((2925) * n3 + (17550) * n4 + (80730) * n5 + (296010) * n6 + (888030) * n7 + (2220075) * n8 + (4686825) * n9 + (8436285) * n10 + (13037895) * n11 + (17383860) * n12) ^ 3 = (23728968900) * n3 * n12 ^ 2 + (142373813400) * n4 * n11 * n12 + (1423738134000) * n4 * n12 ^ 2 + (313222389480) * n5 * n10 * n12 + (170848576080) * n5 * n11 ^ 2 + (7033266381960) * n5 * n11 * n12 + (36533120518440) * n5 * n12 ^ 2 + (522037315800) * n6 * n9 * n12 + (626444778960) * n6 * n10 * n11 + (13155340358160) * n6 * n10 * n12 + (7204114958040) * n6 * n11 ^ 2 + (153165748455720) * n6 * n11 * n12 + (548974441295280) * n6 * n12 ^ 2 + (671190834600) * n7 * n8 * n12 + (894921112800) * n7 * n9 * n11 + (19017073647000) * n7 * n9 * n12 + (492206612040) * n7 * n10 ^ 2 + (22999472598960) * n7 * n10 * n11 + (248206370635080) * n7 * n10 * n12 + (136430723646360) * n7 * n11 ^ 2 + (1991602190480760) * n7 * n11 * n12 + (5524728370787340) * n7 * n12 ^ 2 + (503393125950) * n8 ^ 2 * n11 + (10739053353600) * n8 ^ 2 * n12 + (1230516530100) * n8 * n9 * n10 + (28973071026900) * n8 * n9 * n11 + (315012231705600) * n8 * n9 * n12 + (15996714891300) * n8 * n10 ^ 2 + (383809292252100) * n8 * n10 * n11 + (2831530400899200) * n8 * n10 * n12 + (1561917004683750) * n8 * n11 ^ 2 + (17569986207602400) * n8 * n11 * n12 + (40138106830192800) * n8 * n12 ^ 2 + (227873431500) * n9 ^ 3 + (17842489686450) * n9 ^ 2 * n10 + (214836999641550) * n9 ^ 2 * n11 + (1590573124483200) * n9 ^ 2 * n12 + (238104948574350) * n9 * n10 ^ 2 + (3903310298616300) * n9 * n10 * n11 + (22103656565047200) * n9 * n10 * n12 + (12233963139962850) * n9 * n11 ^ 2 + (112891613616381600) * n9 * n11 * n12 + (220776591067203600) * n9 * n12 ^ 2 + (723543719698800) * n10 ^ 3 + (13652524968889950) * n10 ^ 2 * n11 + (63195570317262240) * n10 ^ 2 * n12 + (70181760797821530) * n10 * n11 ^ 2 + (552442141284564960) * n10 * n11 * n12 + (949618512230113440) * n10 * n12 ^ 2 + (102570745712279130) * n11 ^ 3 + (1061058474309422160) * n11 ^ 2 * n12 + (3268070660047230180) * n11 * n12 ^ 2 + (3049568473699828080) * n12 ^ 3 := by
  ring

set_option maxHeartbeats 8000000 in
theorem perPoly12 (f : ℚ[X]) (hf : f.natDegree ≤ 12)
    (hv : ∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℚ) = (w : ℚ)) :
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : ℤ,
      f.eval (-1 : ℚ) = ((((1) * n0 + (-1) * n1 + (1) * n2 + (-1) * n3 + (1) * n4 + (-1) * n5 + (1) * n6 + (-1) * n7 + (1) * n8 + (-1) * n9 + (1) * n10 + (-1) * n11 + (1) * n12) : ℤ) : ℚ) ∧
      f.eval (0 : ℚ) = ((((1) * n0) : ℤ) : ℚ) ∧
      f.eval (1 : ℚ) = ((((1) * n0 + (1) * n1) : ℤ) : ℚ) ∧
      f.eval (2 : ℚ) = ((((1) * n0 + (2) * n1 + (1) * n2) : ℤ) : ℚ) ∧
      f.eval (8 : ℚ) = ((((1) * n0 + (8) * n1 + (28) * n2 + (56) * n3 + (70) * n4 + (56) * n5 + (28) * n6 + (8) * n7 + (1) * n8) : ℤ) : ℚ) ∧
      f.eval (9 : ℚ) = ((((1) * n0 + (9) * n1 + (36) * n2 + (84) * n3 + (126) * n4 + (126) * n5 + (84) * n6 + (36) * n7 + (9) * n8 + (1) * n9) : ℤ) : ℚ) ∧
      f.eval (10 : ℚ) = ((((1) * n0 + (10) * n1 + (45) * n2 + (120) * n3 + (210) * n4 + (252) * n5 + (210) * n6 + (120) * n7 + (45) * n8 + (10) * n9 + (1) * n10) : ℤ) : ℚ) ∧
      f.eval (11 : ℚ) = ((((1) * n0 + (11) * n1 + (55) * n2 + (165) * n3 + (330) * n4 + (462) * n5 + (462) * n6 + (330) * n7 + (165) * n8 + (55) * n9 + (11) * n10 + (1) * n11) : ℤ) : ℚ) ∧
      f.eval (17 : ℚ) = ((((1) * n0 + (17) * n1 + (136) * n2 + (680) * n3 + (2380) * n4 + (6188) * n5 + (12376) * n6 + (19448) * n7 + (24310) * n8 + (24310) * n9 + (19448) * n10 + (12376) * n11 + (6188) * n12) : ℤ) : ℚ) ∧
      f.eval (18 : ℚ) = ((((1) * n0 + (18) * n1 + (153) * n2 + (816) * n3 + (3060) * n4 + (8568) * n5 + (18564) * n6 + (31824) * n7 + (43758) * n8 + (48620) * n9 + (43758) * n10 + (31824) * n11 + (18564) * n12) : ℤ) : ℚ) ∧
      f.eval (19 : ℚ) = ((((1) * n0 + (19) * n1 + (171) * n2 + (969) * n3 + (3876) * n4 + (11628) * n5 + (27132) * n6 + (50388) * n7 + (75582) * n8 + (92378) * n9 + (92378) * n10 + (75582) * n11 + (50388) * n12) : ℤ) : ℚ) ∧
      f.eval (20 : ℚ) = ((((1) * n0 + (20) * n1 + (190) * n2 + (1140) * n3 + (4845) * n4 + (15504) * n5 + (38760) * n6 + (77520) * n7 + (125970) * n8 + (167960) * n9 + (184756) * n10 + (167960) * n11 + (125970) * n12) : ℤ) : ℚ) ∧
      f.eval (3 : ℚ) = ((((1) * n0 + (3) * n1 + (3) * n2 + (1) * n3) : ℤ) : ℚ) ∧
      f.eval (6 : ℚ) = ((((1) * n0 + (6) * n1 + (15) * n2 + (20) * n3 + (15) * n4 + (6) * n5 + (1) * n6) : ℤ) : ℚ) ∧
      27720 * (derivative f).eval 0 = ((((27720) * n1 + (-13860) * n2 + (9240) * n3 + (-6930) * n4 + (5544) * n5 + (-4620) * n6 + (3960) * n7 + (-3465) * n8 + (3080) * n9 + (-2772) * n10 + (2520) * n11 + (-2310) * n12) : ℤ) : ℚ) ∧
      ∃ E : ℤ, (-1) * f.eval (0 : ℚ) ^ 3 + (27) * f.eval (1 : ℚ) ^ 3 + (-351) * f.eval (2 : ℚ) ^ 3 + (2925) * f.eval (3 : ℚ) ^ 3 + (-17550) * f.eval (4 : ℚ) ^ 3 + (80730) * f.eval (5 : ℚ) ^ 3 + (-296010) * f.eval (6 : ℚ) ^ 3 + (888030) * f.eval (7 : ℚ) ^ 3 + (-2220075) * f.eval (8 : ℚ) ^ 3 + (4686825) * f.eval (9 : ℚ) ^ 3 + (-8436285) * f.eval (10 : ℚ) ^ 3 + (13037895) * f.eval (11 : ℚ) ^ 3 + (-17383860) * f.eval (12 : ℚ) ^ 3 + (20058300) * f.eval (13 : ℚ) ^ 3 + (-20058300) * f.eval (14 : ℚ) ^ 3 + (17383860) * f.eval (15 : ℚ) ^ 3 + (-13037895) * f.eval (16 : ℚ) ^ 3 + (8436285) * f.eval (17 : ℚ) ^ 3 + (-4686825) * f.eval (18 : ℚ) ^ 3 + (2220075) * f.eval (19 : ℚ) ^ 3 + (-888030) * f.eval (20 : ℚ) ^ 3 + (296010) * f.eval (21 : ℚ) ^ 3 + (-80730) * f.eval (22 : ℚ) ^ 3 + (17550) * f.eval (23 : ℚ) ^ 3 + (-2925) * f.eval (24 : ℚ) ^ 3 + (351) * f.eval (25 : ℚ) ^ 3 + (-27) * f.eval (26 : ℚ) ^ 3 + (1) * f.eval (27 : ℚ) ^ 3 = (E : ℚ) ∧ E = (23728968900) * n3 * n12 ^ 2 + (142373813400) * n4 * n11 * n12 + (1423738134000) * n4 * n12 ^ 2 + (313222389480) * n5 * n10 * n12 + (170848576080) * n5 * n11 ^ 2 + (7033266381960) * n5 * n11 * n12 + (36533120518440) * n5 * n12 ^ 2 + (522037315800) * n6 * n9 * n12 + (626444778960) * n6 * n10 * n11 + (13155340358160) * n6 * n10 * n12 + (7204114958040) * n6 * n11 ^ 2 + (153165748455720) * n6 * n11 * n12 + (548974441295280) * n6 * n12 ^ 2 + (671190834600) * n7 * n8 * n12 + (894921112800) * n7 * n9 * n11 + (19017073647000) * n7 * n9 * n12 + (492206612040) * n7 * n10 ^ 2 + (22999472598960) * n7 * n10 * n11 + (248206370635080) * n7 * n10 * n12 + (136430723646360) * n7 * n11 ^ 2 + (1991602190480760) * n7 * n11 * n12 + (5524728370787340) * n7 * n12 ^ 2 + (503393125950) * n8 ^ 2 * n11 + (10739053353600) * n8 ^ 2 * n12 + (1230516530100) * n8 * n9 * n10 + (28973071026900) * n8 * n9 * n11 + (315012231705600) * n8 * n9 * n12 + (15996714891300) * n8 * n10 ^ 2 + (383809292252100) * n8 * n10 * n11 + (2831530400899200) * n8 * n10 * n12 + (1561917004683750) * n8 * n11 ^ 2 + (17569986207602400) * n8 * n11 * n12 + (40138106830192800) * n8 * n12 ^ 2 + (227873431500) * n9 ^ 3 + (17842489686450) * n9 ^ 2 * n10 + (214836999641550) * n9 ^ 2 * n11 + (1590573124483200) * n9 ^ 2 * n12 + (238104948574350) * n9 * n10 ^ 2 + (3903310298616300) * n9 * n10 * n11 + (22103656565047200) * n9 * n10 * n12 + (12233963139962850) * n9 * n11 ^ 2 + (112891613616381600) * n9 * n11 * n12 + (220776591067203600) * n9 * n12 ^ 2 + (723543719698800) * n10 ^ 3 + (13652524968889950) * n10 ^ 2 * n11 + (63195570317262240) * n10 ^ 2 * n12 + (70181760797821530) * n10 * n11 ^ 2 + (552442141284564960) * n10 * n11 * n12 + (949618512230113440) * n10 * n12 ^ 2 + (102570745712279130) * n11 ^ 3 + (1061058474309422160) * n11 ^ 2 * n12 + (3268070660047230180) * n11 * n12 ^ 2 + (3049568473699828080) * n12 ^ 3 := by
  obtain ⟨w0, hw0⟩ := hv 0
  obtain ⟨w1, hw1⟩ := hv 1
  obtain ⟨w2, hw2⟩ := hv 2
  obtain ⟨w3, hw3⟩ := hv 3
  obtain ⟨w4, hw4⟩ := hv 4
  obtain ⟨w5, hw5⟩ := hv 5
  obtain ⟨w6, hw6⟩ := hv 6
  obtain ⟨w7, hw7⟩ := hv 7
  obtain ⟨w8, hw8⟩ := hv 8
  obtain ⟨w9, hw9⟩ := hv 9
  obtain ⟨w10, hw10⟩ := hv 10
  obtain ⟨w11, hw11⟩ := hv 11
  obtain ⟨w12, hw12⟩ := hv 12
  push_cast at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = (1) * w0 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ x : ℤ, x = (-1) * w0 + (1) * w1 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ x : ℤ, x = (1) * w0 + (-2) * w1 + (1) * w2 := ⟨_, rfl⟩
  obtain ⟨n3, hn3⟩ : ∃ x : ℤ, x = (-1) * w0 + (3) * w1 + (-3) * w2 + (1) * w3 := ⟨_, rfl⟩
  obtain ⟨n4, hn4⟩ : ∃ x : ℤ, x = (1) * w0 + (-4) * w1 + (6) * w2 + (-4) * w3 + (1) * w4 := ⟨_, rfl⟩
  obtain ⟨n5, hn5⟩ : ∃ x : ℤ, x = (-1) * w0 + (5) * w1 + (-10) * w2 + (10) * w3 + (-5) * w4 + (1) * w5 := ⟨_, rfl⟩
  obtain ⟨n6, hn6⟩ : ∃ x : ℤ, x = (1) * w0 + (-6) * w1 + (15) * w2 + (-20) * w3 + (15) * w4 + (-6) * w5 + (1) * w6 := ⟨_, rfl⟩
  obtain ⟨n7, hn7⟩ : ∃ x : ℤ, x = (-1) * w0 + (7) * w1 + (-21) * w2 + (35) * w3 + (-35) * w4 + (21) * w5 + (-7) * w6 + (1) * w7 := ⟨_, rfl⟩
  obtain ⟨n8, hn8⟩ : ∃ x : ℤ, x = (1) * w0 + (-8) * w1 + (28) * w2 + (-56) * w3 + (70) * w4 + (-56) * w5 + (28) * w6 + (-8) * w7 + (1) * w8 := ⟨_, rfl⟩
  obtain ⟨n9, hn9⟩ : ∃ x : ℤ, x = (-1) * w0 + (9) * w1 + (-36) * w2 + (84) * w3 + (-126) * w4 + (126) * w5 + (-84) * w6 + (36) * w7 + (-9) * w8 + (1) * w9 := ⟨_, rfl⟩
  obtain ⟨n10, hn10⟩ : ∃ x : ℤ, x = (1) * w0 + (-10) * w1 + (45) * w2 + (-120) * w3 + (210) * w4 + (-252) * w5 + (210) * w6 + (-120) * w7 + (45) * w8 + (-10) * w9 + (1) * w10 := ⟨_, rfl⟩
  obtain ⟨n11, hn11⟩ : ∃ x : ℤ, x = (-1) * w0 + (11) * w1 + (-55) * w2 + (165) * w3 + (-330) * w4 + (462) * w5 + (-462) * w6 + (330) * w7 + (-165) * w8 + (55) * w9 + (-11) * w10 + (1) * w11 := ⟨_, rfl⟩
  obtain ⟨n12, hn12⟩ : ∃ x : ℤ, x = (1) * w0 + (-12) * w1 + (66) * w2 + (-220) * w3 + (495) * w4 + (-792) * w5 + (924) * w6 + (-792) * w7 + (495) * w8 + (-220) * w9 + (66) * w10 + (-12) * w11 + (1) * w12 := ⟨_, rfl⟩
  have v0 : f.eval (0 : ℚ) = ((((1) * n0) : ℤ) : ℚ) := by simp only [hw0, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v1 : f.eval (1 : ℚ) = ((((1) * n0 + (1) * n1) : ℤ) : ℚ) := by simp only [hw1, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v2 : f.eval (2 : ℚ) = ((((1) * n0 + (2) * n1 + (1) * n2) : ℤ) : ℚ) := by simp only [hw2, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v3 : f.eval (3 : ℚ) = ((((1) * n0 + (3) * n1 + (3) * n2 + (1) * n3) : ℤ) : ℚ) := by simp only [hw3, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v4 : f.eval (4 : ℚ) = ((((1) * n0 + (4) * n1 + (6) * n2 + (4) * n3 + (1) * n4) : ℤ) : ℚ) := by simp only [hw4, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v5 : f.eval (5 : ℚ) = ((((1) * n0 + (5) * n1 + (10) * n2 + (10) * n3 + (5) * n4 + (1) * n5) : ℤ) : ℚ) := by simp only [hw5, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v6 : f.eval (6 : ℚ) = ((((1) * n0 + (6) * n1 + (15) * n2 + (20) * n3 + (15) * n4 + (6) * n5 + (1) * n6) : ℤ) : ℚ) := by simp only [hw6, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v7 : f.eval (7 : ℚ) = ((((1) * n0 + (7) * n1 + (21) * n2 + (35) * n3 + (35) * n4 + (21) * n5 + (7) * n6 + (1) * n7) : ℤ) : ℚ) := by simp only [hw7, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v8 : f.eval (8 : ℚ) = ((((1) * n0 + (8) * n1 + (28) * n2 + (56) * n3 + (70) * n4 + (56) * n5 + (28) * n6 + (8) * n7 + (1) * n8) : ℤ) : ℚ) := by simp only [hw8, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v9 : f.eval (9 : ℚ) = ((((1) * n0 + (9) * n1 + (36) * n2 + (84) * n3 + (126) * n4 + (126) * n5 + (84) * n6 + (36) * n7 + (9) * n8 + (1) * n9) : ℤ) : ℚ) := by simp only [hw9, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v10 : f.eval (10 : ℚ) = ((((1) * n0 + (10) * n1 + (45) * n2 + (120) * n3 + (210) * n4 + (252) * n5 + (210) * n6 + (120) * n7 + (45) * n8 + (10) * n9 + (1) * n10) : ℤ) : ℚ) := by simp only [hw10, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v11 : f.eval (11 : ℚ) = ((((1) * n0 + (11) * n1 + (55) * n2 + (165) * n3 + (330) * n4 + (462) * n5 + (462) * n6 + (330) * n7 + (165) * n8 + (55) * n9 + (11) * n10 + (1) * n11) : ℤ) : ℚ) := by simp only [hw11, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v12 : f.eval (12 : ℚ) = ((((1) * n0 + (12) * n1 + (66) * n2 + (220) * n3 + (495) * n4 + (792) * n5 + (924) * n6 + (792) * n7 + (495) * n8 + (220) * n9 + (66) * n10 + (12) * n11 + (1) * n12) : ℤ) : ℚ) := by simp only [hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v13 : f.eval (13 : ℚ) = ((((1) * n0 + (13) * n1 + (78) * n2 + (286) * n3 + (715) * n4 + (1287) * n5 + (1716) * n6 + (1716) * n7 + (1287) * n8 + (715) * n9 + (286) * n10 + (78) * n11 + (13) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (13 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v14 : f.eval (14 : ℚ) = ((((1) * n0 + (14) * n1 + (91) * n2 + (364) * n3 + (1001) * n4 + (2002) * n5 + (3003) * n6 + (3432) * n7 + (3003) * n8 + (2002) * n9 + (1001) * n10 + (364) * n11 + (91) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (14 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v15 : f.eval (15 : ℚ) = ((((1) * n0 + (15) * n1 + (105) * n2 + (455) * n3 + (1365) * n4 + (3003) * n5 + (5005) * n6 + (6435) * n7 + (6435) * n8 + (5005) * n9 + (3003) * n10 + (1365) * n11 + (455) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (15 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v16 : f.eval (16 : ℚ) = ((((1) * n0 + (16) * n1 + (120) * n2 + (560) * n3 + (1820) * n4 + (4368) * n5 + (8008) * n6 + (11440) * n7 + (12870) * n8 + (11440) * n9 + (8008) * n10 + (4368) * n11 + (1820) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (16 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v17 : f.eval (17 : ℚ) = ((((1) * n0 + (17) * n1 + (136) * n2 + (680) * n3 + (2380) * n4 + (6188) * n5 + (12376) * n6 + (19448) * n7 + (24310) * n8 + (24310) * n9 + (19448) * n10 + (12376) * n11 + (6188) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (17 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v18 : f.eval (18 : ℚ) = ((((1) * n0 + (18) * n1 + (153) * n2 + (816) * n3 + (3060) * n4 + (8568) * n5 + (18564) * n6 + (31824) * n7 + (43758) * n8 + (48620) * n9 + (43758) * n10 + (31824) * n11 + (18564) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (18 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v19 : f.eval (19 : ℚ) = ((((1) * n0 + (19) * n1 + (171) * n2 + (969) * n3 + (3876) * n4 + (11628) * n5 + (27132) * n6 + (50388) * n7 + (75582) * n8 + (92378) * n9 + (92378) * n10 + (75582) * n11 + (50388) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (19 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v20 : f.eval (20 : ℚ) = ((((1) * n0 + (20) * n1 + (190) * n2 + (1140) * n3 + (4845) * n4 + (15504) * n5 + (38760) * n6 + (77520) * n7 + (125970) * n8 + (167960) * n9 + (184756) * n10 + (167960) * n11 + (125970) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (20 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v21 : f.eval (21 : ℚ) = ((((1) * n0 + (21) * n1 + (210) * n2 + (1330) * n3 + (5985) * n4 + (20349) * n5 + (54264) * n6 + (116280) * n7 + (203490) * n8 + (293930) * n9 + (352716) * n10 + (352716) * n11 + (293930) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (21 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v22 : f.eval (22 : ℚ) = ((((1) * n0 + (22) * n1 + (231) * n2 + (1540) * n3 + (7315) * n4 + (26334) * n5 + (74613) * n6 + (170544) * n7 + (319770) * n8 + (497420) * n9 + (646646) * n10 + (705432) * n11 + (646646) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (22 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v23 : f.eval (23 : ℚ) = ((((1) * n0 + (23) * n1 + (253) * n2 + (1771) * n3 + (8855) * n4 + (33649) * n5 + (100947) * n6 + (245157) * n7 + (490314) * n8 + (817190) * n9 + (1144066) * n10 + (1352078) * n11 + (1352078) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (23 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v24 : f.eval (24 : ℚ) = ((((1) * n0 + (24) * n1 + (276) * n2 + (2024) * n3 + (10626) * n4 + (42504) * n5 + (134596) * n6 + (346104) * n7 + (735471) * n8 + (1307504) * n9 + (1961256) * n10 + (2496144) * n11 + (2704156) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (24 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v25 : f.eval (25 : ℚ) = ((((1) * n0 + (25) * n1 + (300) * n2 + (2300) * n3 + (12650) * n4 + (53130) * n5 + (177100) * n6 + (480700) * n7 + (1081575) * n8 + (2042975) * n9 + (3268760) * n10 + (4457400) * n11 + (5200300) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (25 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v26 : f.eval (26 : ℚ) = ((((1) * n0 + (26) * n1 + (325) * n2 + (2600) * n3 + (14950) * n4 + (65780) * n5 + (230230) * n6 + (657800) * n7 + (1562275) * n8 + (3124550) * n9 + (5311735) * n10 + (7726160) * n11 + (9657700) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (26 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have v27 : f.eval (27 : ℚ) = ((((1) * n0 + (27) * n1 + (351) * n2 + (2925) * n3 + (17550) * n4 + (80730) * n5 + (296010) * n6 + (888030) * n7 + (2220075) * n8 + (4686825) * n9 + (8436285) * n10 + (13037895) * n11 + (17383860) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (27 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  have vm1 : f.eval (-1 : ℚ) = ((((1) * n0 + (-1) * n1 + (1) * n2 + (-1) * n3 + (1) * n4 + (-1) * n5 + (1) * n6 + (-1) * n7 + (1) * n8 + (-1) * n9 + (1) * n10 + (-1) * n11 + (1) * n12) : ℤ) : ℚ) := by rw [extrap12 f hf (-1 : ℚ)]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  refine ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, vm1, v0, v1, v2, v8, v9, v10, v11, v17, v18, v19, v20, v3, v6, ?_, ?_⟩
  · rw [deriv12 f hf]; simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]; push_cast; ring
  · refine ⟨_, ?_, rfl⟩
    set h : ℚ[X] := C (n0 : ℚ) + C (n1 : ℚ) * X + C ((n2 : ℚ) / 2) * (X * (X - 1)) with hh
    have hsplit : ∀ r : ℚ, f.eval r ^ 3 = (f - h).eval r ^ 3 +
        (3 * (f - h) ^ 2 * h + 3 * (f - h) * h ^ 2 + h ^ 3).eval r := by
      intro r
      simp only [eval_sub, eval_add, eval_mul, eval_pow]
      norm_num
      ring
    have hhd : h.natDegree ≤ 2 := by rw [hh]; compute_degree!
    have hgd : (f - h).natDegree ≤ 12 := (natDegree_sub_le f h).trans (max_le hf (by omega))
    have h3 : (3 : ℚ[X]).natDegree ≤ 0 := by simp
    have hB : (3 * (f - h) ^ 2 * h + 3 * (f - h) * h ^ 2 + h ^ 3).natDegree ≤ 26 := by
      have e1 : (3 * (f - h) ^ 2 * h).natDegree ≤ 0 + 2 * 12 + 2 :=
        natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 (natDegree_pow_le_of_le 2 hgd)) hhd
      have e2 : (3 * (f - h) * h ^ 2).natDegree ≤ 0 + 12 + 2 * 2 :=
        natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 hgd) (natDegree_pow_le_of_le 2 hhd)
      have e3 : (h ^ 3).natDegree ≤ 3 * 2 := natDegree_pow_le_of_le 3 hhd
      exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by omega) (by omega)) (by omega)
    have hz := diff27 _ hB
    have hg : ∀ r : ℚ, (f - h).eval r = f.eval r - ((n0 : ℚ) + (n1 : ℚ) * r + (n2 : ℚ) / 2 * (r * (r - 1))) := by
      intro r
      simp only [hh, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have g0 : (f - h).eval (0 : ℚ) = (((0) : ℤ) : ℚ) := by rw [hg, v0]; push_cast; ring
    have g1 : (f - h).eval (1 : ℚ) = (((0) : ℤ) : ℚ) := by rw [hg, v1]; push_cast; ring
    have g2 : (f - h).eval (2 : ℚ) = (((0) : ℤ) : ℚ) := by rw [hg, v2]; push_cast; ring
    have g3 : (f - h).eval (3 : ℚ) = ((((1) * n3) : ℤ) : ℚ) := by rw [hg, v3]; push_cast; ring
    have g4 : (f - h).eval (4 : ℚ) = ((((4) * n3 + (1) * n4) : ℤ) : ℚ) := by rw [hg, v4]; push_cast; ring
    have g5 : (f - h).eval (5 : ℚ) = ((((10) * n3 + (5) * n4 + (1) * n5) : ℤ) : ℚ) := by rw [hg, v5]; push_cast; ring
    have g6 : (f - h).eval (6 : ℚ) = ((((20) * n3 + (15) * n4 + (6) * n5 + (1) * n6) : ℤ) : ℚ) := by rw [hg, v6]; push_cast; ring
    have g7 : (f - h).eval (7 : ℚ) = ((((35) * n3 + (35) * n4 + (21) * n5 + (7) * n6 + (1) * n7) : ℤ) : ℚ) := by rw [hg, v7]; push_cast; ring
    have g8 : (f - h).eval (8 : ℚ) = ((((56) * n3 + (70) * n4 + (56) * n5 + (28) * n6 + (8) * n7 + (1) * n8) : ℤ) : ℚ) := by rw [hg, v8]; push_cast; ring
    have g9 : (f - h).eval (9 : ℚ) = ((((84) * n3 + (126) * n4 + (126) * n5 + (84) * n6 + (36) * n7 + (9) * n8 + (1) * n9) : ℤ) : ℚ) := by rw [hg, v9]; push_cast; ring
    have g10 : (f - h).eval (10 : ℚ) = ((((120) * n3 + (210) * n4 + (252) * n5 + (210) * n6 + (120) * n7 + (45) * n8 + (10) * n9 + (1) * n10) : ℤ) : ℚ) := by rw [hg, v10]; push_cast; ring
    have g11 : (f - h).eval (11 : ℚ) = ((((165) * n3 + (330) * n4 + (462) * n5 + (462) * n6 + (330) * n7 + (165) * n8 + (55) * n9 + (11) * n10 + (1) * n11) : ℤ) : ℚ) := by rw [hg, v11]; push_cast; ring
    have g12 : (f - h).eval (12 : ℚ) = ((((220) * n3 + (495) * n4 + (792) * n5 + (924) * n6 + (792) * n7 + (495) * n8 + (220) * n9 + (66) * n10 + (12) * n11 + (1) * n12) : ℤ) : ℚ) := by rw [hg, v12]; push_cast; ring
    have g13 : (f - h).eval (13 : ℚ) = ((((286) * n3 + (715) * n4 + (1287) * n5 + (1716) * n6 + (1716) * n7 + (1287) * n8 + (715) * n9 + (286) * n10 + (78) * n11 + (13) * n12) : ℤ) : ℚ) := by rw [hg, v13]; push_cast; ring
    have g14 : (f - h).eval (14 : ℚ) = ((((364) * n3 + (1001) * n4 + (2002) * n5 + (3003) * n6 + (3432) * n7 + (3003) * n8 + (2002) * n9 + (1001) * n10 + (364) * n11 + (91) * n12) : ℤ) : ℚ) := by rw [hg, v14]; push_cast; ring
    have g15 : (f - h).eval (15 : ℚ) = ((((455) * n3 + (1365) * n4 + (3003) * n5 + (5005) * n6 + (6435) * n7 + (6435) * n8 + (5005) * n9 + (3003) * n10 + (1365) * n11 + (455) * n12) : ℤ) : ℚ) := by rw [hg, v15]; push_cast; ring
    have g16 : (f - h).eval (16 : ℚ) = ((((560) * n3 + (1820) * n4 + (4368) * n5 + (8008) * n6 + (11440) * n7 + (12870) * n8 + (11440) * n9 + (8008) * n10 + (4368) * n11 + (1820) * n12) : ℤ) : ℚ) := by rw [hg, v16]; push_cast; ring
    have g17 : (f - h).eval (17 : ℚ) = ((((680) * n3 + (2380) * n4 + (6188) * n5 + (12376) * n6 + (19448) * n7 + (24310) * n8 + (24310) * n9 + (19448) * n10 + (12376) * n11 + (6188) * n12) : ℤ) : ℚ) := by rw [hg, v17]; push_cast; ring
    have g18 : (f - h).eval (18 : ℚ) = ((((816) * n3 + (3060) * n4 + (8568) * n5 + (18564) * n6 + (31824) * n7 + (43758) * n8 + (48620) * n9 + (43758) * n10 + (31824) * n11 + (18564) * n12) : ℤ) : ℚ) := by rw [hg, v18]; push_cast; ring
    have g19 : (f - h).eval (19 : ℚ) = ((((969) * n3 + (3876) * n4 + (11628) * n5 + (27132) * n6 + (50388) * n7 + (75582) * n8 + (92378) * n9 + (92378) * n10 + (75582) * n11 + (50388) * n12) : ℤ) : ℚ) := by rw [hg, v19]; push_cast; ring
    have g20 : (f - h).eval (20 : ℚ) = ((((1140) * n3 + (4845) * n4 + (15504) * n5 + (38760) * n6 + (77520) * n7 + (125970) * n8 + (167960) * n9 + (184756) * n10 + (167960) * n11 + (125970) * n12) : ℤ) : ℚ) := by rw [hg, v20]; push_cast; ring
    have g21 : (f - h).eval (21 : ℚ) = ((((1330) * n3 + (5985) * n4 + (20349) * n5 + (54264) * n6 + (116280) * n7 + (203490) * n8 + (293930) * n9 + (352716) * n10 + (352716) * n11 + (293930) * n12) : ℤ) : ℚ) := by rw [hg, v21]; push_cast; ring
    have g22 : (f - h).eval (22 : ℚ) = ((((1540) * n3 + (7315) * n4 + (26334) * n5 + (74613) * n6 + (170544) * n7 + (319770) * n8 + (497420) * n9 + (646646) * n10 + (705432) * n11 + (646646) * n12) : ℤ) : ℚ) := by rw [hg, v22]; push_cast; ring
    have g23 : (f - h).eval (23 : ℚ) = ((((1771) * n3 + (8855) * n4 + (33649) * n5 + (100947) * n6 + (245157) * n7 + (490314) * n8 + (817190) * n9 + (1144066) * n10 + (1352078) * n11 + (1352078) * n12) : ℤ) : ℚ) := by rw [hg, v23]; push_cast; ring
    have g24 : (f - h).eval (24 : ℚ) = ((((2024) * n3 + (10626) * n4 + (42504) * n5 + (134596) * n6 + (346104) * n7 + (735471) * n8 + (1307504) * n9 + (1961256) * n10 + (2496144) * n11 + (2704156) * n12) : ℤ) : ℚ) := by rw [hg, v24]; push_cast; ring
    have g25 : (f - h).eval (25 : ℚ) = ((((2300) * n3 + (12650) * n4 + (53130) * n5 + (177100) * n6 + (480700) * n7 + (1081575) * n8 + (2042975) * n9 + (3268760) * n10 + (4457400) * n11 + (5200300) * n12) : ℤ) : ℚ) := by rw [hg, v25]; push_cast; ring
    have g26 : (f - h).eval (26 : ℚ) = ((((2600) * n3 + (14950) * n4 + (65780) * n5 + (230230) * n6 + (657800) * n7 + (1562275) * n8 + (3124550) * n9 + (5311735) * n10 + (7726160) * n11 + (9657700) * n12) : ℤ) : ℚ) := by rw [hg, v26]; push_cast; ring
    have g27 : (f - h).eval (27 : ℚ) = ((((2925) * n3 + (17550) * n4 + (80730) * n5 + (296010) * n6 + (888030) * n7 + (2220075) * n8 + (4686825) * n9 + (8436285) * n10 + (13037895) * n11 + (17383860) * n12) : ℤ) : ℚ) := by rw [hg, v27]; push_cast; ring
    rw [hsplit (0 : ℚ), hsplit (1 : ℚ), hsplit (2 : ℚ), hsplit (3 : ℚ), hsplit (4 : ℚ), hsplit (5 : ℚ), hsplit (6 : ℚ), hsplit (7 : ℚ), hsplit (8 : ℚ), hsplit (9 : ℚ), hsplit (10 : ℚ), hsplit (11 : ℚ), hsplit (12 : ℚ), hsplit (13 : ℚ), hsplit (14 : ℚ), hsplit (15 : ℚ), hsplit (16 : ℚ), hsplit (17 : ℚ), hsplit (18 : ℚ), hsplit (19 : ℚ), hsplit (20 : ℚ), hsplit (21 : ℚ), hsplit (22 : ℚ), hsplit (23 : ℚ), hsplit (24 : ℚ), hsplit (25 : ℚ), hsplit (26 : ℚ), hsplit (27 : ℚ)]
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27]
    rw [splitSum28, hz, add_zero]
    exact_mod_cast e27id10 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12

theorem e27sub (n0 n1 n2 n3 n4 n5 n6 n7 n8 m9 m10 m11 m12 : ℤ) :
    ∃ q : ℤ, (23728968900) * n3 * (3 * m12) ^ 2 + (142373813400) * n4 * (3 * m11) * (3 * m12) + (1423738134000) * n4 * (3 * m12) ^ 2 + (313222389480) * n5 * (3 * m10) * (3 * m12) + (170848576080) * n5 * (3 * m11) ^ 2 + (7033266381960) * n5 * (3 * m11) * (3 * m12) + (36533120518440) * n5 * (3 * m12) ^ 2 + (522037315800) * n6 * (3 * m9) * (3 * m12) + (626444778960) * n6 * (3 * m10) * (3 * m11) + (13155340358160) * n6 * (3 * m10) * (3 * m12) + (7204114958040) * n6 * (3 * m11) ^ 2 + (153165748455720) * n6 * (3 * m11) * (3 * m12) + (548974441295280) * n6 * (3 * m12) ^ 2 + (671190834600) * n7 * n8 * (3 * m12) + (894921112800) * n7 * (3 * m9) * (3 * m11) + (19017073647000) * n7 * (3 * m9) * (3 * m12) + (492206612040) * n7 * (3 * m10) ^ 2 + (22999472598960) * n7 * (3 * m10) * (3 * m11) + (248206370635080) * n7 * (3 * m10) * (3 * m12) + (136430723646360) * n7 * (3 * m11) ^ 2 + (1991602190480760) * n7 * (3 * m11) * (3 * m12) + (5524728370787340) * n7 * (3 * m12) ^ 2 + (503393125950) * n8 ^ 2 * (3 * m11) + (10739053353600) * n8 ^ 2 * (3 * m12) + (1230516530100) * n8 * (3 * m9) * (3 * m10) + (28973071026900) * n8 * (3 * m9) * (3 * m11) + (315012231705600) * n8 * (3 * m9) * (3 * m12) + (15996714891300) * n8 * (3 * m10) ^ 2 + (383809292252100) * n8 * (3 * m10) * (3 * m11) + (2831530400899200) * n8 * (3 * m10) * (3 * m12) + (1561917004683750) * n8 * (3 * m11) ^ 2 + (17569986207602400) * n8 * (3 * m11) * (3 * m12) + (40138106830192800) * n8 * (3 * m12) ^ 2 + (227873431500) * (3 * m9) ^ 3 + (17842489686450) * (3 * m9) ^ 2 * (3 * m10) + (214836999641550) * (3 * m9) ^ 2 * (3 * m11) + (1590573124483200) * (3 * m9) ^ 2 * (3 * m12) + (238104948574350) * (3 * m9) * (3 * m10) ^ 2 + (3903310298616300) * (3 * m9) * (3 * m10) * (3 * m11) + (22103656565047200) * (3 * m9) * (3 * m10) * (3 * m12) + (12233963139962850) * (3 * m9) * (3 * m11) ^ 2 + (112891613616381600) * (3 * m9) * (3 * m11) * (3 * m12) + (220776591067203600) * (3 * m9) * (3 * m12) ^ 2 + (723543719698800) * (3 * m10) ^ 3 + (13652524968889950) * (3 * m10) ^ 2 * (3 * m11) + (63195570317262240) * (3 * m10) ^ 2 * (3 * m12) + (70181760797821530) * (3 * m10) * (3 * m11) ^ 2 + (552442141284564960) * (3 * m10) * (3 * m11) * (3 * m12) + (949618512230113440) * (3 * m10) * (3 * m12) ^ 2 + (102570745712279130) * (3 * m11) ^ 3 + (1061058474309422160) * (3 * m11) ^ 2 * (3 * m12) + (3268070660047230180) * (3 * m11) * (3 * m12) ^ 2 + (3049568473699828080) * (3 * m12) ^ 3 =
      81 * 75957810500 * m9 ^ 3 + 243 * q :=
  ⟨(878850700) * n3 * m12 ^ 2 + (5273104200) * n4 * m11 * m12 + (52731042000) * n4 * m12 ^ 2 + (11600829240) * n5 * m10 * m12 + (6327725040) * n5 * m11 ^ 2 + (260491347480) * n5 * m11 * m12 + (1353078537720) * n5 * m12 ^ 2 + (19334715400) * n6 * m9 * m12 + (23201658480) * n6 * m10 * m11 + (487234828080) * n6 * m10 * m12 + (266819072520) * n6 * m11 ^ 2 + (5672805498360) * n6 * m11 * m12 + (20332386714640) * n6 * m12 ^ 2 + (8286306600) * n7 * n8 * m12 + (33145226400) * n7 * m9 * m11 + (704336061000) * n7 * m9 * m12 + (18229874520) * n7 * m10 ^ 2 + (851832318480) * n7 * m10 * m11 + (9192828542040) * n7 * m10 * m12 + (5052989764680) * n7 * m11 ^ 2 + (73763044091880) * n7 * m11 * m12 + (204619569288420) * n7 * m12 ^ 2 + (6214729950) * n8 ^ 2 * m11 + (132580905600) * n8 ^ 2 * m12 + (45574686300) * n8 * m9 * m10 + (1073076704700) * n8 * m9 * m11 + (11667119692800) * n8 * m9 * m12 + (592470921900) * n8 * m10 ^ 2 + (14215158972300) * n8 * m10 * m11 + (104871496329600) * n8 * m10 * m12 + (57848777951250) * n8 * m11 ^ 2 + (650740229911200) * n8 * m11 * m12 + (1486596549266400) * n8 * m12 ^ 2 + (1982498854050) * m9 ^ 2 * m10 + (23870777737950) * m9 ^ 2 * m11 + (176730347164800) * m9 ^ 2 * m12 + (26456105397150) * m9 * m10 ^ 2 + (433701144290700) * m9 * m10 * m11 + (2455961840560800) * m9 * m10 * m12 + (1359329237773650) * m9 * m11 ^ 2 + (12543512624042400) * m9 * m11 * m12 + (24530732340800400) * m9 * m12 ^ 2 + (80393746633200) * m10 ^ 3 + (1516947218765550) * m10 ^ 2 * m11 + (7021730035251360) * m10 ^ 2 * m12 + (7797973421980170) * m10 * m11 ^ 2 + (61382460142729440) * m10 * m11 * m12 + (105513168025568160) * m10 * m12 ^ 2 + (11396749523586570) * m11 ^ 3 + (117895386034380240) * m11 ^ 2 * m12 + (363118962227470020) * m11 * m12 ^ 2 + (338840941522203120) * m12 ^ 3, by ring⟩

theorem cube9 (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨ (x % 3 = 1 ∧ x ^ 3 % 9 = 1) ∨ (x % 3 = 2 ∧ x ^ 3 % 9 = 8) := by
  have h9 : x = 9 * (x / 9) + x % 9 := by omega
  have hr0 : 0 ≤ x % 9 := Int.emod_nonneg x (by norm_num)
  have hr1 : x % 9 < 9 := Int.emod_lt_of_pos x (by norm_num)
  have hc : x ^ 3 = (x % 9) ^ 3 + 9 * (81 * (x / 9) ^ 3 + 27 * (x / 9) ^ 2 * (x % 9)
      + 3 * (x / 9) * (x % 9) ^ 2) := by
    conv_lhs => rw [h9]
    ring
  have h3 : x % 3 = (x % 9) % 3 := by omega
  rw [hc, Int.add_mul_emod_self_left, h3]
  generalize x % 9 = r at hr0 hr1 ⊢
  interval_cases r <;> norm_num

theorem pt34 (A B C D : ℤ)
    (h : (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) % 9 = 3 ∨ (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) % 9 = 4) :
    A % 3 ≠ 2 ∧ B % 3 ≠ 2 ∧ C % 3 ≠ 2 ∧ D % 3 ≠ 2 := by
  have hA := cube9 A
  have hB := cube9 B
  have hC := cube9 C
  have hD := cube9 D
  generalize A ^ 3 = A3 at *
  generalize B ^ 3 = B3 at *
  generalize C ^ 3 = C3 at *
  generalize D ^ 3 = D3 at *
  omega

theorem pt56 (A B C D : ℤ)
    (h : (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) % 9 = 5 ∨ (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) % 9 = 6) :
    A % 3 ≠ 1 ∧ B % 3 ≠ 1 ∧ C % 3 ≠ 1 ∧ D % 3 ≠ 1 := by
  have hA := cube9 A
  have hB := cube9 B
  have hC := cube9 C
  have hD := cube9 D
  generalize A ^ 3 = A3 at *
  generalize B ^ 3 = B3 at *
  generalize C ^ 3 = C3 at *
  generalize D ^ 3 = D3 at *
  omega

theorem pt4 (A B C D : ℤ) (h : (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) % 9 = 4) :
    A % 3 = 1 ∧ B % 3 = 1 ∧ C % 3 = 1 ∧ D % 3 = 1 := by
  have hA := cube9 A
  have hB := cube9 B
  have hC := cube9 C
  have hD := cube9 D
  generalize A ^ 3 = A3 at *
  generalize B ^ 3 = B3 at *
  generalize C ^ 3 = C3 at *
  generalize D ^ 3 = D3 at *
  omega

theorem cubeInt (b : ℤ) : (3 : ℤ) ∣ b ^ 3 - b := by
  have h := cube9 b
  generalize b ^ 3 = b3 at h ⊢
  omega

theorem perIndex12 (w0 S y k : ℤ) (h0 : w0 % 3 = 1) (hS : S = 9240 * y + 9 * k) :
    ∃ t : ℤ, w0 ^ 2 * S - 9240 * y = 9 * t := by
  obtain ⟨e, he⟩ : ∃ e, w0 = 1 + 3 * e := ⟨w0 / 3, by omega⟩
  refine ⟨k + 6160 * e * y + 6 * e * k + e ^ 2 * (9240 * y + 9 * k), ?_⟩
  rw [he, hS]
  ring

theorem apStep (u v w e : ℤ) (he0 : 0 ≤ e) (he3 : e < 3) (hap : (3 : ℤ) ∣ w - 2 * v + u)
    (hu : u % 3 ≠ e) (hv : v % 3 ≠ e) (hw : w % 3 ≠ e) : (3 : ℤ) ∣ v - u := by
  have h1 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have h2 : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  interval_cases e <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega

set_option maxHeartbeats 16000000 in
theorem coreTwelve (β : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (β i).eval (z : ℚ) = (w : ℚ))
    (hdeg : ∀ i, (β i).natDegree ≤ 12)
    (hs : ∑ i : Fin 4, β i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hP : P % 9 = 1) (hQ : Q % 9 = 4) : False := by
  have hz : ∀ z : ℚ, (β 0).eval z ^ 3 + (β 1).eval z ^ 3 + (β 2).eval z ^ 3 + (β 3).eval z ^ 3
      = (P : ℚ) * z + Q := by
    intro z
    have h := congrArg (fun p : Polynomial ℚ => p.eval z) hs
    simp only [eval_finsetSum, eval_pow, eval_add, eval_mul, eval_C, eval_X, Fin.sum_univ_four] at h
    exact h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, eam1, ea0, ea1, ea2, ea8, ea9, ea10, ea11, ea17, ea18, ea19, ea20, ea3, ea6, hda, Ea, hEa, hEa2⟩ :=
    perPoly12 (β 0) (hdeg 0) (hv 0)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, ebm1, eb0, eb1, eb2, eb8, eb9, eb10, eb11, eb17, eb18, eb19, eb20, eb3, eb6, hdb, Eb, hEb, hEb2⟩ :=
    perPoly12 (β 1) (hdeg 1) (hv 1)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ecm1, ec0, ec1, ec2, ec8, ec9, ec10, ec11, ec17, ec18, ec19, ec20, ec3, ec6, hdc, Ec, hEc, hEc2⟩ :=
    perPoly12 (β 2) (hdeg 2) (hv 2)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, edm1, ed0, ed1, ed2, ed8, ed9, ed10, ed11, ed17, ed18, ed19, ed20, ed3, ed6, hdd, Ed, hEd, hEd2⟩ :=
    perPoly12 (β 3) (hdeg 3) (hv 3)
  have csm1 : ((1) * a0 + (-1) * a1 + (1) * a2 + (-1) * a3 + (1) * a4 + (-1) * a5 + (1) * a6 + (-1) * a7 + (1) * a8 + (-1) * a9 + (1) * a10 + (-1) * a11 + (1) * a12) ^ 3 + ((1) * b0 + (-1) * b1 + (1) * b2 + (-1) * b3 + (1) * b4 + (-1) * b5 + (1) * b6 + (-1) * b7 + (1) * b8 + (-1) * b9 + (1) * b10 + (-1) * b11 + (1) * b12) ^ 3 + ((1) * c0 + (-1) * c1 + (1) * c2 + (-1) * c3 + (1) * c4 + (-1) * c5 + (1) * c6 + (-1) * c7 + (1) * c8 + (-1) * c9 + (1) * c10 + (-1) * c11 + (1) * c12) ^ 3 + ((1) * d0 + (-1) * d1 + (1) * d2 + (-1) * d3 + (1) * d4 + (-1) * d5 + (1) * d6 + (-1) * d7 + (1) * d8 + (-1) * d9 + (1) * d10 + (-1) * d11 + (1) * d12) ^ 3 = P * (-1) + Q := by
    have h := hz (-1 : ℚ)
    rw [eam1, ebm1, ecm1, edm1] at h
    exact_mod_cast h
  have cs0 : ((1) * a0) ^ 3 + ((1) * b0) ^ 3 + ((1) * c0) ^ 3 + ((1) * d0) ^ 3 = P * (0) + Q := by
    have h := hz (0 : ℚ)
    rw [ea0, eb0, ec0, ed0] at h
    exact_mod_cast h
  have cs1 : ((1) * a0 + (1) * a1) ^ 3 + ((1) * b0 + (1) * b1) ^ 3 + ((1) * c0 + (1) * c1) ^ 3 + ((1) * d0 + (1) * d1) ^ 3 = P * (1) + Q := by
    have h := hz (1 : ℚ)
    rw [ea1, eb1, ec1, ed1] at h
    exact_mod_cast h
  have cs2 : ((1) * a0 + (2) * a1 + (1) * a2) ^ 3 + ((1) * b0 + (2) * b1 + (1) * b2) ^ 3 + ((1) * c0 + (2) * c1 + (1) * c2) ^ 3 + ((1) * d0 + (2) * d1 + (1) * d2) ^ 3 = P * (2) + Q := by
    have h := hz (2 : ℚ)
    rw [ea2, eb2, ec2, ed2] at h
    exact_mod_cast h
  have cs8 : ((1) * a0 + (8) * a1 + (28) * a2 + (56) * a3 + (70) * a4 + (56) * a5 + (28) * a6 + (8) * a7 + (1) * a8) ^ 3 + ((1) * b0 + (8) * b1 + (28) * b2 + (56) * b3 + (70) * b4 + (56) * b5 + (28) * b6 + (8) * b7 + (1) * b8) ^ 3 + ((1) * c0 + (8) * c1 + (28) * c2 + (56) * c3 + (70) * c4 + (56) * c5 + (28) * c6 + (8) * c7 + (1) * c8) ^ 3 + ((1) * d0 + (8) * d1 + (28) * d2 + (56) * d3 + (70) * d4 + (56) * d5 + (28) * d6 + (8) * d7 + (1) * d8) ^ 3 = P * (8) + Q := by
    have h := hz (8 : ℚ)
    rw [ea8, eb8, ec8, ed8] at h
    exact_mod_cast h
  have cs9 : ((1) * a0 + (9) * a1 + (36) * a2 + (84) * a3 + (126) * a4 + (126) * a5 + (84) * a6 + (36) * a7 + (9) * a8 + (1) * a9) ^ 3 + ((1) * b0 + (9) * b1 + (36) * b2 + (84) * b3 + (126) * b4 + (126) * b5 + (84) * b6 + (36) * b7 + (9) * b8 + (1) * b9) ^ 3 + ((1) * c0 + (9) * c1 + (36) * c2 + (84) * c3 + (126) * c4 + (126) * c5 + (84) * c6 + (36) * c7 + (9) * c8 + (1) * c9) ^ 3 + ((1) * d0 + (9) * d1 + (36) * d2 + (84) * d3 + (126) * d4 + (126) * d5 + (84) * d6 + (36) * d7 + (9) * d8 + (1) * d9) ^ 3 = P * (9) + Q := by
    have h := hz (9 : ℚ)
    rw [ea9, eb9, ec9, ed9] at h
    exact_mod_cast h
  have cs10 : ((1) * a0 + (10) * a1 + (45) * a2 + (120) * a3 + (210) * a4 + (252) * a5 + (210) * a6 + (120) * a7 + (45) * a8 + (10) * a9 + (1) * a10) ^ 3 + ((1) * b0 + (10) * b1 + (45) * b2 + (120) * b3 + (210) * b4 + (252) * b5 + (210) * b6 + (120) * b7 + (45) * b8 + (10) * b9 + (1) * b10) ^ 3 + ((1) * c0 + (10) * c1 + (45) * c2 + (120) * c3 + (210) * c4 + (252) * c5 + (210) * c6 + (120) * c7 + (45) * c8 + (10) * c9 + (1) * c10) ^ 3 + ((1) * d0 + (10) * d1 + (45) * d2 + (120) * d3 + (210) * d4 + (252) * d5 + (210) * d6 + (120) * d7 + (45) * d8 + (10) * d9 + (1) * d10) ^ 3 = P * (10) + Q := by
    have h := hz (10 : ℚ)
    rw [ea10, eb10, ec10, ed10] at h
    exact_mod_cast h
  have cs11 : ((1) * a0 + (11) * a1 + (55) * a2 + (165) * a3 + (330) * a4 + (462) * a5 + (462) * a6 + (330) * a7 + (165) * a8 + (55) * a9 + (11) * a10 + (1) * a11) ^ 3 + ((1) * b0 + (11) * b1 + (55) * b2 + (165) * b3 + (330) * b4 + (462) * b5 + (462) * b6 + (330) * b7 + (165) * b8 + (55) * b9 + (11) * b10 + (1) * b11) ^ 3 + ((1) * c0 + (11) * c1 + (55) * c2 + (165) * c3 + (330) * c4 + (462) * c5 + (462) * c6 + (330) * c7 + (165) * c8 + (55) * c9 + (11) * c10 + (1) * c11) ^ 3 + ((1) * d0 + (11) * d1 + (55) * d2 + (165) * d3 + (330) * d4 + (462) * d5 + (462) * d6 + (330) * d7 + (165) * d8 + (55) * d9 + (11) * d10 + (1) * d11) ^ 3 = P * (11) + Q := by
    have h := hz (11 : ℚ)
    rw [ea11, eb11, ec11, ed11] at h
    exact_mod_cast h
  have cs17 : ((1) * a0 + (17) * a1 + (136) * a2 + (680) * a3 + (2380) * a4 + (6188) * a5 + (12376) * a6 + (19448) * a7 + (24310) * a8 + (24310) * a9 + (19448) * a10 + (12376) * a11 + (6188) * a12) ^ 3 + ((1) * b0 + (17) * b1 + (136) * b2 + (680) * b3 + (2380) * b4 + (6188) * b5 + (12376) * b6 + (19448) * b7 + (24310) * b8 + (24310) * b9 + (19448) * b10 + (12376) * b11 + (6188) * b12) ^ 3 + ((1) * c0 + (17) * c1 + (136) * c2 + (680) * c3 + (2380) * c4 + (6188) * c5 + (12376) * c6 + (19448) * c7 + (24310) * c8 + (24310) * c9 + (19448) * c10 + (12376) * c11 + (6188) * c12) ^ 3 + ((1) * d0 + (17) * d1 + (136) * d2 + (680) * d3 + (2380) * d4 + (6188) * d5 + (12376) * d6 + (19448) * d7 + (24310) * d8 + (24310) * d9 + (19448) * d10 + (12376) * d11 + (6188) * d12) ^ 3 = P * (17) + Q := by
    have h := hz (17 : ℚ)
    rw [ea17, eb17, ec17, ed17] at h
    exact_mod_cast h
  have cs18 : ((1) * a0 + (18) * a1 + (153) * a2 + (816) * a3 + (3060) * a4 + (8568) * a5 + (18564) * a6 + (31824) * a7 + (43758) * a8 + (48620) * a9 + (43758) * a10 + (31824) * a11 + (18564) * a12) ^ 3 + ((1) * b0 + (18) * b1 + (153) * b2 + (816) * b3 + (3060) * b4 + (8568) * b5 + (18564) * b6 + (31824) * b7 + (43758) * b8 + (48620) * b9 + (43758) * b10 + (31824) * b11 + (18564) * b12) ^ 3 + ((1) * c0 + (18) * c1 + (153) * c2 + (816) * c3 + (3060) * c4 + (8568) * c5 + (18564) * c6 + (31824) * c7 + (43758) * c8 + (48620) * c9 + (43758) * c10 + (31824) * c11 + (18564) * c12) ^ 3 + ((1) * d0 + (18) * d1 + (153) * d2 + (816) * d3 + (3060) * d4 + (8568) * d5 + (18564) * d6 + (31824) * d7 + (43758) * d8 + (48620) * d9 + (43758) * d10 + (31824) * d11 + (18564) * d12) ^ 3 = P * (18) + Q := by
    have h := hz (18 : ℚ)
    rw [ea18, eb18, ec18, ed18] at h
    exact_mod_cast h
  have cs19 : ((1) * a0 + (19) * a1 + (171) * a2 + (969) * a3 + (3876) * a4 + (11628) * a5 + (27132) * a6 + (50388) * a7 + (75582) * a8 + (92378) * a9 + (92378) * a10 + (75582) * a11 + (50388) * a12) ^ 3 + ((1) * b0 + (19) * b1 + (171) * b2 + (969) * b3 + (3876) * b4 + (11628) * b5 + (27132) * b6 + (50388) * b7 + (75582) * b8 + (92378) * b9 + (92378) * b10 + (75582) * b11 + (50388) * b12) ^ 3 + ((1) * c0 + (19) * c1 + (171) * c2 + (969) * c3 + (3876) * c4 + (11628) * c5 + (27132) * c6 + (50388) * c7 + (75582) * c8 + (92378) * c9 + (92378) * c10 + (75582) * c11 + (50388) * c12) ^ 3 + ((1) * d0 + (19) * d1 + (171) * d2 + (969) * d3 + (3876) * d4 + (11628) * d5 + (27132) * d6 + (50388) * d7 + (75582) * d8 + (92378) * d9 + (92378) * d10 + (75582) * d11 + (50388) * d12) ^ 3 = P * (19) + Q := by
    have h := hz (19 : ℚ)
    rw [ea19, eb19, ec19, ed19] at h
    exact_mod_cast h
  have cs20 : ((1) * a0 + (20) * a1 + (190) * a2 + (1140) * a3 + (4845) * a4 + (15504) * a5 + (38760) * a6 + (77520) * a7 + (125970) * a8 + (167960) * a9 + (184756) * a10 + (167960) * a11 + (125970) * a12) ^ 3 + ((1) * b0 + (20) * b1 + (190) * b2 + (1140) * b3 + (4845) * b4 + (15504) * b5 + (38760) * b6 + (77520) * b7 + (125970) * b8 + (167960) * b9 + (184756) * b10 + (167960) * b11 + (125970) * b12) ^ 3 + ((1) * c0 + (20) * c1 + (190) * c2 + (1140) * c3 + (4845) * c4 + (15504) * c5 + (38760) * c6 + (77520) * c7 + (125970) * c8 + (167960) * c9 + (184756) * c10 + (167960) * c11 + (125970) * c12) ^ 3 + ((1) * d0 + (20) * d1 + (190) * d2 + (1140) * d3 + (4845) * d4 + (15504) * d5 + (38760) * d6 + (77520) * d7 + (125970) * d8 + (167960) * d9 + (184756) * d10 + (167960) * d11 + (125970) * d12) ^ 3 = P * (20) + Q := by
    have h := hz (20 : ℚ)
    rw [ea20, eb20, ec20, ed20] at h
    exact_mod_cast h
  have cs3 : ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3) ^ 3 + ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3) ^ 3 + ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3) ^ 3 + ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3) ^ 3 = P * (3) + Q := by
    have h := hz (3 : ℚ)
    rw [ea3, eb3, ec3, ed3] at h
    exact_mod_cast h
  have cs6 : ((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6) ^ 3 + ((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6) ^ 3 + ((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6) ^ 3 + ((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6) ^ 3 = P * (6) + Q := by
    have h := hz (6 : ℚ)
    rw [ea6, eb6, ec6, ed6] at h
    exact_mod_cast h
  have rm1 := pt34 ((1) * a0 + (-1) * a1 + (1) * a2 + (-1) * a3 + (1) * a4 + (-1) * a5 + (1) * a6 + (-1) * a7 + (1) * a8 + (-1) * a9 + (1) * a10 + (-1) * a11 + (1) * a12) ((1) * b0 + (-1) * b1 + (1) * b2 + (-1) * b3 + (1) * b4 + (-1) * b5 + (1) * b6 + (-1) * b7 + (1) * b8 + (-1) * b9 + (1) * b10 + (-1) * b11 + (1) * b12) ((1) * c0 + (-1) * c1 + (1) * c2 + (-1) * c3 + (1) * c4 + (-1) * c5 + (1) * c6 + (-1) * c7 + (1) * c8 + (-1) * c9 + (1) * c10 + (-1) * c11 + (1) * c12) ((1) * d0 + (-1) * d1 + (1) * d2 + (-1) * d3 + (1) * d4 + (-1) * d5 + (1) * d6 + (-1) * d7 + (1) * d8 + (-1) * d9 + (1) * d10 + (-1) * d11 + (1) * d12) (by rw [csm1]; clear * - hP hQ; omega)
  have r0 := pt34 ((1) * a0) ((1) * b0) ((1) * c0) ((1) * d0) (by rw [cs0]; clear * - hP hQ; omega)
  have r1 := pt56 ((1) * a0 + (1) * a1) ((1) * b0 + (1) * b1) ((1) * c0 + (1) * c1) ((1) * d0 + (1) * d1) (by rw [cs1]; clear * - hP hQ; omega)
  have r2 := pt56 ((1) * a0 + (2) * a1 + (1) * a2) ((1) * b0 + (2) * b1 + (1) * b2) ((1) * c0 + (2) * c1 + (1) * c2) ((1) * d0 + (2) * d1 + (1) * d2) (by rw [cs2]; clear * - hP hQ; omega)
  have r8 := pt34 ((1) * a0 + (8) * a1 + (28) * a2 + (56) * a3 + (70) * a4 + (56) * a5 + (28) * a6 + (8) * a7 + (1) * a8) ((1) * b0 + (8) * b1 + (28) * b2 + (56) * b3 + (70) * b4 + (56) * b5 + (28) * b6 + (8) * b7 + (1) * b8) ((1) * c0 + (8) * c1 + (28) * c2 + (56) * c3 + (70) * c4 + (56) * c5 + (28) * c6 + (8) * c7 + (1) * c8) ((1) * d0 + (8) * d1 + (28) * d2 + (56) * d3 + (70) * d4 + (56) * d5 + (28) * d6 + (8) * d7 + (1) * d8) (by rw [cs8]; clear * - hP hQ; omega)
  have r9 := pt34 ((1) * a0 + (9) * a1 + (36) * a2 + (84) * a3 + (126) * a4 + (126) * a5 + (84) * a6 + (36) * a7 + (9) * a8 + (1) * a9) ((1) * b0 + (9) * b1 + (36) * b2 + (84) * b3 + (126) * b4 + (126) * b5 + (84) * b6 + (36) * b7 + (9) * b8 + (1) * b9) ((1) * c0 + (9) * c1 + (36) * c2 + (84) * c3 + (126) * c4 + (126) * c5 + (84) * c6 + (36) * c7 + (9) * c8 + (1) * c9) ((1) * d0 + (9) * d1 + (36) * d2 + (84) * d3 + (126) * d4 + (126) * d5 + (84) * d6 + (36) * d7 + (9) * d8 + (1) * d9) (by rw [cs9]; clear * - hP hQ; omega)
  have r10 := pt56 ((1) * a0 + (10) * a1 + (45) * a2 + (120) * a3 + (210) * a4 + (252) * a5 + (210) * a6 + (120) * a7 + (45) * a8 + (10) * a9 + (1) * a10) ((1) * b0 + (10) * b1 + (45) * b2 + (120) * b3 + (210) * b4 + (252) * b5 + (210) * b6 + (120) * b7 + (45) * b8 + (10) * b9 + (1) * b10) ((1) * c0 + (10) * c1 + (45) * c2 + (120) * c3 + (210) * c4 + (252) * c5 + (210) * c6 + (120) * c7 + (45) * c8 + (10) * c9 + (1) * c10) ((1) * d0 + (10) * d1 + (45) * d2 + (120) * d3 + (210) * d4 + (252) * d5 + (210) * d6 + (120) * d7 + (45) * d8 + (10) * d9 + (1) * d10) (by rw [cs10]; clear * - hP hQ; omega)
  have r11 := pt56 ((1) * a0 + (11) * a1 + (55) * a2 + (165) * a3 + (330) * a4 + (462) * a5 + (462) * a6 + (330) * a7 + (165) * a8 + (55) * a9 + (11) * a10 + (1) * a11) ((1) * b0 + (11) * b1 + (55) * b2 + (165) * b3 + (330) * b4 + (462) * b5 + (462) * b6 + (330) * b7 + (165) * b8 + (55) * b9 + (11) * b10 + (1) * b11) ((1) * c0 + (11) * c1 + (55) * c2 + (165) * c3 + (330) * c4 + (462) * c5 + (462) * c6 + (330) * c7 + (165) * c8 + (55) * c9 + (11) * c10 + (1) * c11) ((1) * d0 + (11) * d1 + (55) * d2 + (165) * d3 + (330) * d4 + (462) * d5 + (462) * d6 + (330) * d7 + (165) * d8 + (55) * d9 + (11) * d10 + (1) * d11) (by rw [cs11]; clear * - hP hQ; omega)
  have r17 := pt34 ((1) * a0 + (17) * a1 + (136) * a2 + (680) * a3 + (2380) * a4 + (6188) * a5 + (12376) * a6 + (19448) * a7 + (24310) * a8 + (24310) * a9 + (19448) * a10 + (12376) * a11 + (6188) * a12) ((1) * b0 + (17) * b1 + (136) * b2 + (680) * b3 + (2380) * b4 + (6188) * b5 + (12376) * b6 + (19448) * b7 + (24310) * b8 + (24310) * b9 + (19448) * b10 + (12376) * b11 + (6188) * b12) ((1) * c0 + (17) * c1 + (136) * c2 + (680) * c3 + (2380) * c4 + (6188) * c5 + (12376) * c6 + (19448) * c7 + (24310) * c8 + (24310) * c9 + (19448) * c10 + (12376) * c11 + (6188) * c12) ((1) * d0 + (17) * d1 + (136) * d2 + (680) * d3 + (2380) * d4 + (6188) * d5 + (12376) * d6 + (19448) * d7 + (24310) * d8 + (24310) * d9 + (19448) * d10 + (12376) * d11 + (6188) * d12) (by rw [cs17]; clear * - hP hQ; omega)
  have r18 := pt34 ((1) * a0 + (18) * a1 + (153) * a2 + (816) * a3 + (3060) * a4 + (8568) * a5 + (18564) * a6 + (31824) * a7 + (43758) * a8 + (48620) * a9 + (43758) * a10 + (31824) * a11 + (18564) * a12) ((1) * b0 + (18) * b1 + (153) * b2 + (816) * b3 + (3060) * b4 + (8568) * b5 + (18564) * b6 + (31824) * b7 + (43758) * b8 + (48620) * b9 + (43758) * b10 + (31824) * b11 + (18564) * b12) ((1) * c0 + (18) * c1 + (153) * c2 + (816) * c3 + (3060) * c4 + (8568) * c5 + (18564) * c6 + (31824) * c7 + (43758) * c8 + (48620) * c9 + (43758) * c10 + (31824) * c11 + (18564) * c12) ((1) * d0 + (18) * d1 + (153) * d2 + (816) * d3 + (3060) * d4 + (8568) * d5 + (18564) * d6 + (31824) * d7 + (43758) * d8 + (48620) * d9 + (43758) * d10 + (31824) * d11 + (18564) * d12) (by rw [cs18]; clear * - hP hQ; omega)
  have r19 := pt56 ((1) * a0 + (19) * a1 + (171) * a2 + (969) * a3 + (3876) * a4 + (11628) * a5 + (27132) * a6 + (50388) * a7 + (75582) * a8 + (92378) * a9 + (92378) * a10 + (75582) * a11 + (50388) * a12) ((1) * b0 + (19) * b1 + (171) * b2 + (969) * b3 + (3876) * b4 + (11628) * b5 + (27132) * b6 + (50388) * b7 + (75582) * b8 + (92378) * b9 + (92378) * b10 + (75582) * b11 + (50388) * b12) ((1) * c0 + (19) * c1 + (171) * c2 + (969) * c3 + (3876) * c4 + (11628) * c5 + (27132) * c6 + (50388) * c7 + (75582) * c8 + (92378) * c9 + (92378) * c10 + (75582) * c11 + (50388) * c12) ((1) * d0 + (19) * d1 + (171) * d2 + (969) * d3 + (3876) * d4 + (11628) * d5 + (27132) * d6 + (50388) * d7 + (75582) * d8 + (92378) * d9 + (92378) * d10 + (75582) * d11 + (50388) * d12) (by rw [cs19]; clear * - hP hQ; omega)
  have r20 := pt56 ((1) * a0 + (20) * a1 + (190) * a2 + (1140) * a3 + (4845) * a4 + (15504) * a5 + (38760) * a6 + (77520) * a7 + (125970) * a8 + (167960) * a9 + (184756) * a10 + (167960) * a11 + (125970) * a12) ((1) * b0 + (20) * b1 + (190) * b2 + (1140) * b3 + (4845) * b4 + (15504) * b5 + (38760) * b6 + (77520) * b7 + (125970) * b8 + (167960) * b9 + (184756) * b10 + (167960) * b11 + (125970) * b12) ((1) * c0 + (20) * c1 + (190) * c2 + (1140) * c3 + (4845) * c4 + (15504) * c5 + (38760) * c6 + (77520) * c7 + (125970) * c8 + (167960) * c9 + (184756) * c10 + (167960) * c11 + (125970) * c12) ((1) * d0 + (20) * d1 + (190) * d2 + (1140) * d3 + (4845) * d4 + (15504) * d5 + (38760) * d6 + (77520) * d7 + (125970) * d8 + (167960) * d9 + (184756) * d10 + (167960) * d11 + (125970) * d12) (by rw [cs20]; clear * - hP hQ; omega)
  have r0' := pt4 ((1) * a0) ((1) * b0) ((1) * c0) ((1) * d0) (by rw [cs0]; clear * - hP hQ; omega)
  have apam1 : (3 : ℤ) ∣ ((1) * a0 + (17) * a1 + (136) * a2 + (680) * a3 + (2380) * a4 + (6188) * a5 + (12376) * a6 + (19448) * a7 + (24310) * a8 + (24310) * a9 + (19448) * a10 + (12376) * a11 + (6188) * a12) - 2 * ((1) * a0 + (8) * a1 + (28) * a2 + (56) * a3 + (70) * a4 + (56) * a5 + (28) * a6 + (8) * a7 + (1) * a8) + ((1) * a0 + (-1) * a1 + (1) * a2 + (-1) * a3 + (1) * a4 + (-1) * a5 + (1) * a6 + (-1) * a7 + (1) * a8 + (-1) * a9 + (1) * a10 + (-1) * a11 + (1) * a12) := ⟨((27) * a2 + (189) * a3 + (747) * a4 + (2025) * a5 + (4107) * a6 + (6477) * a7 + (8103) * a8 + (8103) * a9 + (6483) * a10 + (4125) * a11 + (2063) * a12), by ring⟩
  obtain ⟨kam1, hkam1⟩ := apStep ((1) * a0 + (-1) * a1 + (1) * a2 + (-1) * a3 + (1) * a4 + (-1) * a5 + (1) * a6 + (-1) * a7 + (1) * a8 + (-1) * a9 + (1) * a10 + (-1) * a11 + (1) * a12) ((1) * a0 + (8) * a1 + (28) * a2 + (56) * a3 + (70) * a4 + (56) * a5 + (28) * a6 + (8) * a7 + (1) * a8) ((1) * a0 + (17) * a1 + (136) * a2 + (680) * a3 + (2380) * a4 + (6188) * a5 + (12376) * a6 + (19448) * a7 + (24310) * a8 + (24310) * a9 + (19448) * a10 + (12376) * a11 + (6188) * a12) 2 (by norm_num) (by norm_num) apam1 rm1.1 r8.1 r17.1
  have apa0 : (3 : ℤ) ∣ ((1) * a0 + (18) * a1 + (153) * a2 + (816) * a3 + (3060) * a4 + (8568) * a5 + (18564) * a6 + (31824) * a7 + (43758) * a8 + (48620) * a9 + (43758) * a10 + (31824) * a11 + (18564) * a12) - 2 * ((1) * a0 + (9) * a1 + (36) * a2 + (84) * a3 + (126) * a4 + (126) * a5 + (84) * a6 + (36) * a7 + (9) * a8 + (1) * a9) + ((1) * a0) := ⟨((27) * a2 + (216) * a3 + (936) * a4 + (2772) * a5 + (6132) * a6 + (10584) * a7 + (14580) * a8 + (16206) * a9 + (14586) * a10 + (10608) * a11 + (6188) * a12), by ring⟩
  obtain ⟨ka0, hka0⟩ := apStep ((1) * a0) ((1) * a0 + (9) * a1 + (36) * a2 + (84) * a3 + (126) * a4 + (126) * a5 + (84) * a6 + (36) * a7 + (9) * a8 + (1) * a9) ((1) * a0 + (18) * a1 + (153) * a2 + (816) * a3 + (3060) * a4 + (8568) * a5 + (18564) * a6 + (31824) * a7 + (43758) * a8 + (48620) * a9 + (43758) * a10 + (31824) * a11 + (18564) * a12) 2 (by norm_num) (by norm_num) apa0 r0.1 r9.1 r18.1
  have apa1 : (3 : ℤ) ∣ ((1) * a0 + (19) * a1 + (171) * a2 + (969) * a3 + (3876) * a4 + (11628) * a5 + (27132) * a6 + (50388) * a7 + (75582) * a8 + (92378) * a9 + (92378) * a10 + (75582) * a11 + (50388) * a12) - 2 * ((1) * a0 + (10) * a1 + (45) * a2 + (120) * a3 + (210) * a4 + (252) * a5 + (210) * a6 + (120) * a7 + (45) * a8 + (10) * a9 + (1) * a10) + ((1) * a0 + (1) * a1) := ⟨((27) * a2 + (243) * a3 + (1152) * a4 + (3708) * a5 + (8904) * a6 + (16716) * a7 + (25164) * a8 + (30786) * a9 + (30792) * a10 + (25194) * a11 + (16796) * a12), by ring⟩
  obtain ⟨ka1, hka1⟩ := apStep ((1) * a0 + (1) * a1) ((1) * a0 + (10) * a1 + (45) * a2 + (120) * a3 + (210) * a4 + (252) * a5 + (210) * a6 + (120) * a7 + (45) * a8 + (10) * a9 + (1) * a10) ((1) * a0 + (19) * a1 + (171) * a2 + (969) * a3 + (3876) * a4 + (11628) * a5 + (27132) * a6 + (50388) * a7 + (75582) * a8 + (92378) * a9 + (92378) * a10 + (75582) * a11 + (50388) * a12) 1 (by norm_num) (by norm_num) apa1 r1.1 r10.1 r19.1
  have apa2 : (3 : ℤ) ∣ ((1) * a0 + (20) * a1 + (190) * a2 + (1140) * a3 + (4845) * a4 + (15504) * a5 + (38760) * a6 + (77520) * a7 + (125970) * a8 + (167960) * a9 + (184756) * a10 + (167960) * a11 + (125970) * a12) - 2 * ((1) * a0 + (11) * a1 + (55) * a2 + (165) * a3 + (330) * a4 + (462) * a5 + (462) * a6 + (330) * a7 + (165) * a8 + (55) * a9 + (11) * a10 + (1) * a11) + ((1) * a0 + (2) * a1 + (1) * a2) := ⟨((27) * a2 + (270) * a3 + (1395) * a4 + (4860) * a5 + (12612) * a6 + (25620) * a7 + (41880) * a8 + (55950) * a9 + (61578) * a10 + (55986) * a11 + (41990) * a12), by ring⟩
  obtain ⟨ka2, hka2⟩ := apStep ((1) * a0 + (2) * a1 + (1) * a2) ((1) * a0 + (11) * a1 + (55) * a2 + (165) * a3 + (330) * a4 + (462) * a5 + (462) * a6 + (330) * a7 + (165) * a8 + (55) * a9 + (11) * a10 + (1) * a11) ((1) * a0 + (20) * a1 + (190) * a2 + (1140) * a3 + (4845) * a4 + (15504) * a5 + (38760) * a6 + (77520) * a7 + (125970) * a8 + (167960) * a9 + (184756) * a10 + (167960) * a11 + (125970) * a12) 1 (by norm_num) (by norm_num) apa2 r2.1 r11.1 r20.1
  obtain ⟨am9, ham9⟩ : ∃ m : ℤ, a9 = 3 * m := ⟨(1) * ka0 + (-3) * a1 + (-12) * a2 + (-28) * a3 + (-42) * a4 + (-42) * a5 + (-28) * a6 + (-12) * a7 + (-3) * a8, by linear_combination 1 * hka0⟩
  obtain ⟨am10, ham10⟩ : ∃ m : ℤ, a10 = 3 * m := ⟨(1) * ka1 + (-3) * a1 + (-15) * a2 + (-40) * a3 + (-70) * a4 + (-84) * a5 + (-70) * a6 + (-40) * a7 + (-15) * a8 + (-10) * am9, by linear_combination 1 * hka1 + (-10) * ham9⟩
  obtain ⟨am11, ham11⟩ : ∃ m : ℤ, a11 = 3 * m := ⟨(1) * ka2 + (-3) * a1 + (-18) * a2 + (-55) * a3 + (-110) * a4 + (-154) * a5 + (-154) * a6 + (-110) * a7 + (-55) * a8 + (-55) * am9 + (-11) * am10, by linear_combination 1 * hka2 + (-55) * ham9 + (-11) * ham10⟩
  obtain ⟨am12, ham12⟩ : ∃ m : ℤ, a12 = 3 * m := ⟨(-1) * kam1 + (3) * a1 + (9) * a2 + (19) * a3 + (23) * a4 + (19) * a5 + (9) * a6 + (3) * a7 + (1) * am9 + (-1) * am10 + (1) * am11, by linear_combination -1 * hkam1 + (1) * ham9 + (-1) * ham10 + (1) * ham11⟩
  have apbm1 : (3 : ℤ) ∣ ((1) * b0 + (17) * b1 + (136) * b2 + (680) * b3 + (2380) * b4 + (6188) * b5 + (12376) * b6 + (19448) * b7 + (24310) * b8 + (24310) * b9 + (19448) * b10 + (12376) * b11 + (6188) * b12) - 2 * ((1) * b0 + (8) * b1 + (28) * b2 + (56) * b3 + (70) * b4 + (56) * b5 + (28) * b6 + (8) * b7 + (1) * b8) + ((1) * b0 + (-1) * b1 + (1) * b2 + (-1) * b3 + (1) * b4 + (-1) * b5 + (1) * b6 + (-1) * b7 + (1) * b8 + (-1) * b9 + (1) * b10 + (-1) * b11 + (1) * b12) := ⟨((27) * b2 + (189) * b3 + (747) * b4 + (2025) * b5 + (4107) * b6 + (6477) * b7 + (8103) * b8 + (8103) * b9 + (6483) * b10 + (4125) * b11 + (2063) * b12), by ring⟩
  obtain ⟨kbm1, hkbm1⟩ := apStep ((1) * b0 + (-1) * b1 + (1) * b2 + (-1) * b3 + (1) * b4 + (-1) * b5 + (1) * b6 + (-1) * b7 + (1) * b8 + (-1) * b9 + (1) * b10 + (-1) * b11 + (1) * b12) ((1) * b0 + (8) * b1 + (28) * b2 + (56) * b3 + (70) * b4 + (56) * b5 + (28) * b6 + (8) * b7 + (1) * b8) ((1) * b0 + (17) * b1 + (136) * b2 + (680) * b3 + (2380) * b4 + (6188) * b5 + (12376) * b6 + (19448) * b7 + (24310) * b8 + (24310) * b9 + (19448) * b10 + (12376) * b11 + (6188) * b12) 2 (by norm_num) (by norm_num) apbm1 rm1.2.1 r8.2.1 r17.2.1
  have apb0 : (3 : ℤ) ∣ ((1) * b0 + (18) * b1 + (153) * b2 + (816) * b3 + (3060) * b4 + (8568) * b5 + (18564) * b6 + (31824) * b7 + (43758) * b8 + (48620) * b9 + (43758) * b10 + (31824) * b11 + (18564) * b12) - 2 * ((1) * b0 + (9) * b1 + (36) * b2 + (84) * b3 + (126) * b4 + (126) * b5 + (84) * b6 + (36) * b7 + (9) * b8 + (1) * b9) + ((1) * b0) := ⟨((27) * b2 + (216) * b3 + (936) * b4 + (2772) * b5 + (6132) * b6 + (10584) * b7 + (14580) * b8 + (16206) * b9 + (14586) * b10 + (10608) * b11 + (6188) * b12), by ring⟩
  obtain ⟨kb0, hkb0⟩ := apStep ((1) * b0) ((1) * b0 + (9) * b1 + (36) * b2 + (84) * b3 + (126) * b4 + (126) * b5 + (84) * b6 + (36) * b7 + (9) * b8 + (1) * b9) ((1) * b0 + (18) * b1 + (153) * b2 + (816) * b3 + (3060) * b4 + (8568) * b5 + (18564) * b6 + (31824) * b7 + (43758) * b8 + (48620) * b9 + (43758) * b10 + (31824) * b11 + (18564) * b12) 2 (by norm_num) (by norm_num) apb0 r0.2.1 r9.2.1 r18.2.1
  have apb1 : (3 : ℤ) ∣ ((1) * b0 + (19) * b1 + (171) * b2 + (969) * b3 + (3876) * b4 + (11628) * b5 + (27132) * b6 + (50388) * b7 + (75582) * b8 + (92378) * b9 + (92378) * b10 + (75582) * b11 + (50388) * b12) - 2 * ((1) * b0 + (10) * b1 + (45) * b2 + (120) * b3 + (210) * b4 + (252) * b5 + (210) * b6 + (120) * b7 + (45) * b8 + (10) * b9 + (1) * b10) + ((1) * b0 + (1) * b1) := ⟨((27) * b2 + (243) * b3 + (1152) * b4 + (3708) * b5 + (8904) * b6 + (16716) * b7 + (25164) * b8 + (30786) * b9 + (30792) * b10 + (25194) * b11 + (16796) * b12), by ring⟩
  obtain ⟨kb1, hkb1⟩ := apStep ((1) * b0 + (1) * b1) ((1) * b0 + (10) * b1 + (45) * b2 + (120) * b3 + (210) * b4 + (252) * b5 + (210) * b6 + (120) * b7 + (45) * b8 + (10) * b9 + (1) * b10) ((1) * b0 + (19) * b1 + (171) * b2 + (969) * b3 + (3876) * b4 + (11628) * b5 + (27132) * b6 + (50388) * b7 + (75582) * b8 + (92378) * b9 + (92378) * b10 + (75582) * b11 + (50388) * b12) 1 (by norm_num) (by norm_num) apb1 r1.2.1 r10.2.1 r19.2.1
  have apb2 : (3 : ℤ) ∣ ((1) * b0 + (20) * b1 + (190) * b2 + (1140) * b3 + (4845) * b4 + (15504) * b5 + (38760) * b6 + (77520) * b7 + (125970) * b8 + (167960) * b9 + (184756) * b10 + (167960) * b11 + (125970) * b12) - 2 * ((1) * b0 + (11) * b1 + (55) * b2 + (165) * b3 + (330) * b4 + (462) * b5 + (462) * b6 + (330) * b7 + (165) * b8 + (55) * b9 + (11) * b10 + (1) * b11) + ((1) * b0 + (2) * b1 + (1) * b2) := ⟨((27) * b2 + (270) * b3 + (1395) * b4 + (4860) * b5 + (12612) * b6 + (25620) * b7 + (41880) * b8 + (55950) * b9 + (61578) * b10 + (55986) * b11 + (41990) * b12), by ring⟩
  obtain ⟨kb2, hkb2⟩ := apStep ((1) * b0 + (2) * b1 + (1) * b2) ((1) * b0 + (11) * b1 + (55) * b2 + (165) * b3 + (330) * b4 + (462) * b5 + (462) * b6 + (330) * b7 + (165) * b8 + (55) * b9 + (11) * b10 + (1) * b11) ((1) * b0 + (20) * b1 + (190) * b2 + (1140) * b3 + (4845) * b4 + (15504) * b5 + (38760) * b6 + (77520) * b7 + (125970) * b8 + (167960) * b9 + (184756) * b10 + (167960) * b11 + (125970) * b12) 1 (by norm_num) (by norm_num) apb2 r2.2.1 r11.2.1 r20.2.1
  obtain ⟨bm9, hbm9⟩ : ∃ m : ℤ, b9 = 3 * m := ⟨(1) * kb0 + (-3) * b1 + (-12) * b2 + (-28) * b3 + (-42) * b4 + (-42) * b5 + (-28) * b6 + (-12) * b7 + (-3) * b8, by linear_combination 1 * hkb0⟩
  obtain ⟨bm10, hbm10⟩ : ∃ m : ℤ, b10 = 3 * m := ⟨(1) * kb1 + (-3) * b1 + (-15) * b2 + (-40) * b3 + (-70) * b4 + (-84) * b5 + (-70) * b6 + (-40) * b7 + (-15) * b8 + (-10) * bm9, by linear_combination 1 * hkb1 + (-10) * hbm9⟩
  obtain ⟨bm11, hbm11⟩ : ∃ m : ℤ, b11 = 3 * m := ⟨(1) * kb2 + (-3) * b1 + (-18) * b2 + (-55) * b3 + (-110) * b4 + (-154) * b5 + (-154) * b6 + (-110) * b7 + (-55) * b8 + (-55) * bm9 + (-11) * bm10, by linear_combination 1 * hkb2 + (-55) * hbm9 + (-11) * hbm10⟩
  obtain ⟨bm12, hbm12⟩ : ∃ m : ℤ, b12 = 3 * m := ⟨(-1) * kbm1 + (3) * b1 + (9) * b2 + (19) * b3 + (23) * b4 + (19) * b5 + (9) * b6 + (3) * b7 + (1) * bm9 + (-1) * bm10 + (1) * bm11, by linear_combination -1 * hkbm1 + (1) * hbm9 + (-1) * hbm10 + (1) * hbm11⟩
  have apcm1 : (3 : ℤ) ∣ ((1) * c0 + (17) * c1 + (136) * c2 + (680) * c3 + (2380) * c4 + (6188) * c5 + (12376) * c6 + (19448) * c7 + (24310) * c8 + (24310) * c9 + (19448) * c10 + (12376) * c11 + (6188) * c12) - 2 * ((1) * c0 + (8) * c1 + (28) * c2 + (56) * c3 + (70) * c4 + (56) * c5 + (28) * c6 + (8) * c7 + (1) * c8) + ((1) * c0 + (-1) * c1 + (1) * c2 + (-1) * c3 + (1) * c4 + (-1) * c5 + (1) * c6 + (-1) * c7 + (1) * c8 + (-1) * c9 + (1) * c10 + (-1) * c11 + (1) * c12) := ⟨((27) * c2 + (189) * c3 + (747) * c4 + (2025) * c5 + (4107) * c6 + (6477) * c7 + (8103) * c8 + (8103) * c9 + (6483) * c10 + (4125) * c11 + (2063) * c12), by ring⟩
  obtain ⟨kcm1, hkcm1⟩ := apStep ((1) * c0 + (-1) * c1 + (1) * c2 + (-1) * c3 + (1) * c4 + (-1) * c5 + (1) * c6 + (-1) * c7 + (1) * c8 + (-1) * c9 + (1) * c10 + (-1) * c11 + (1) * c12) ((1) * c0 + (8) * c1 + (28) * c2 + (56) * c3 + (70) * c4 + (56) * c5 + (28) * c6 + (8) * c7 + (1) * c8) ((1) * c0 + (17) * c1 + (136) * c2 + (680) * c3 + (2380) * c4 + (6188) * c5 + (12376) * c6 + (19448) * c7 + (24310) * c8 + (24310) * c9 + (19448) * c10 + (12376) * c11 + (6188) * c12) 2 (by norm_num) (by norm_num) apcm1 rm1.2.2.1 r8.2.2.1 r17.2.2.1
  have apc0 : (3 : ℤ) ∣ ((1) * c0 + (18) * c1 + (153) * c2 + (816) * c3 + (3060) * c4 + (8568) * c5 + (18564) * c6 + (31824) * c7 + (43758) * c8 + (48620) * c9 + (43758) * c10 + (31824) * c11 + (18564) * c12) - 2 * ((1) * c0 + (9) * c1 + (36) * c2 + (84) * c3 + (126) * c4 + (126) * c5 + (84) * c6 + (36) * c7 + (9) * c8 + (1) * c9) + ((1) * c0) := ⟨((27) * c2 + (216) * c3 + (936) * c4 + (2772) * c5 + (6132) * c6 + (10584) * c7 + (14580) * c8 + (16206) * c9 + (14586) * c10 + (10608) * c11 + (6188) * c12), by ring⟩
  obtain ⟨kc0, hkc0⟩ := apStep ((1) * c0) ((1) * c0 + (9) * c1 + (36) * c2 + (84) * c3 + (126) * c4 + (126) * c5 + (84) * c6 + (36) * c7 + (9) * c8 + (1) * c9) ((1) * c0 + (18) * c1 + (153) * c2 + (816) * c3 + (3060) * c4 + (8568) * c5 + (18564) * c6 + (31824) * c7 + (43758) * c8 + (48620) * c9 + (43758) * c10 + (31824) * c11 + (18564) * c12) 2 (by norm_num) (by norm_num) apc0 r0.2.2.1 r9.2.2.1 r18.2.2.1
  have apc1 : (3 : ℤ) ∣ ((1) * c0 + (19) * c1 + (171) * c2 + (969) * c3 + (3876) * c4 + (11628) * c5 + (27132) * c6 + (50388) * c7 + (75582) * c8 + (92378) * c9 + (92378) * c10 + (75582) * c11 + (50388) * c12) - 2 * ((1) * c0 + (10) * c1 + (45) * c2 + (120) * c3 + (210) * c4 + (252) * c5 + (210) * c6 + (120) * c7 + (45) * c8 + (10) * c9 + (1) * c10) + ((1) * c0 + (1) * c1) := ⟨((27) * c2 + (243) * c3 + (1152) * c4 + (3708) * c5 + (8904) * c6 + (16716) * c7 + (25164) * c8 + (30786) * c9 + (30792) * c10 + (25194) * c11 + (16796) * c12), by ring⟩
  obtain ⟨kc1, hkc1⟩ := apStep ((1) * c0 + (1) * c1) ((1) * c0 + (10) * c1 + (45) * c2 + (120) * c3 + (210) * c4 + (252) * c5 + (210) * c6 + (120) * c7 + (45) * c8 + (10) * c9 + (1) * c10) ((1) * c0 + (19) * c1 + (171) * c2 + (969) * c3 + (3876) * c4 + (11628) * c5 + (27132) * c6 + (50388) * c7 + (75582) * c8 + (92378) * c9 + (92378) * c10 + (75582) * c11 + (50388) * c12) 1 (by norm_num) (by norm_num) apc1 r1.2.2.1 r10.2.2.1 r19.2.2.1
  have apc2 : (3 : ℤ) ∣ ((1) * c0 + (20) * c1 + (190) * c2 + (1140) * c3 + (4845) * c4 + (15504) * c5 + (38760) * c6 + (77520) * c7 + (125970) * c8 + (167960) * c9 + (184756) * c10 + (167960) * c11 + (125970) * c12) - 2 * ((1) * c0 + (11) * c1 + (55) * c2 + (165) * c3 + (330) * c4 + (462) * c5 + (462) * c6 + (330) * c7 + (165) * c8 + (55) * c9 + (11) * c10 + (1) * c11) + ((1) * c0 + (2) * c1 + (1) * c2) := ⟨((27) * c2 + (270) * c3 + (1395) * c4 + (4860) * c5 + (12612) * c6 + (25620) * c7 + (41880) * c8 + (55950) * c9 + (61578) * c10 + (55986) * c11 + (41990) * c12), by ring⟩
  obtain ⟨kc2, hkc2⟩ := apStep ((1) * c0 + (2) * c1 + (1) * c2) ((1) * c0 + (11) * c1 + (55) * c2 + (165) * c3 + (330) * c4 + (462) * c5 + (462) * c6 + (330) * c7 + (165) * c8 + (55) * c9 + (11) * c10 + (1) * c11) ((1) * c0 + (20) * c1 + (190) * c2 + (1140) * c3 + (4845) * c4 + (15504) * c5 + (38760) * c6 + (77520) * c7 + (125970) * c8 + (167960) * c9 + (184756) * c10 + (167960) * c11 + (125970) * c12) 1 (by norm_num) (by norm_num) apc2 r2.2.2.1 r11.2.2.1 r20.2.2.1
  obtain ⟨cm9, hcm9⟩ : ∃ m : ℤ, c9 = 3 * m := ⟨(1) * kc0 + (-3) * c1 + (-12) * c2 + (-28) * c3 + (-42) * c4 + (-42) * c5 + (-28) * c6 + (-12) * c7 + (-3) * c8, by linear_combination 1 * hkc0⟩
  obtain ⟨cm10, hcm10⟩ : ∃ m : ℤ, c10 = 3 * m := ⟨(1) * kc1 + (-3) * c1 + (-15) * c2 + (-40) * c3 + (-70) * c4 + (-84) * c5 + (-70) * c6 + (-40) * c7 + (-15) * c8 + (-10) * cm9, by linear_combination 1 * hkc1 + (-10) * hcm9⟩
  obtain ⟨cm11, hcm11⟩ : ∃ m : ℤ, c11 = 3 * m := ⟨(1) * kc2 + (-3) * c1 + (-18) * c2 + (-55) * c3 + (-110) * c4 + (-154) * c5 + (-154) * c6 + (-110) * c7 + (-55) * c8 + (-55) * cm9 + (-11) * cm10, by linear_combination 1 * hkc2 + (-55) * hcm9 + (-11) * hcm10⟩
  obtain ⟨cm12, hcm12⟩ : ∃ m : ℤ, c12 = 3 * m := ⟨(-1) * kcm1 + (3) * c1 + (9) * c2 + (19) * c3 + (23) * c4 + (19) * c5 + (9) * c6 + (3) * c7 + (1) * cm9 + (-1) * cm10 + (1) * cm11, by linear_combination -1 * hkcm1 + (1) * hcm9 + (-1) * hcm10 + (1) * hcm11⟩
  have apdm1 : (3 : ℤ) ∣ ((1) * d0 + (17) * d1 + (136) * d2 + (680) * d3 + (2380) * d4 + (6188) * d5 + (12376) * d6 + (19448) * d7 + (24310) * d8 + (24310) * d9 + (19448) * d10 + (12376) * d11 + (6188) * d12) - 2 * ((1) * d0 + (8) * d1 + (28) * d2 + (56) * d3 + (70) * d4 + (56) * d5 + (28) * d6 + (8) * d7 + (1) * d8) + ((1) * d0 + (-1) * d1 + (1) * d2 + (-1) * d3 + (1) * d4 + (-1) * d5 + (1) * d6 + (-1) * d7 + (1) * d8 + (-1) * d9 + (1) * d10 + (-1) * d11 + (1) * d12) := ⟨((27) * d2 + (189) * d3 + (747) * d4 + (2025) * d5 + (4107) * d6 + (6477) * d7 + (8103) * d8 + (8103) * d9 + (6483) * d10 + (4125) * d11 + (2063) * d12), by ring⟩
  obtain ⟨kdm1, hkdm1⟩ := apStep ((1) * d0 + (-1) * d1 + (1) * d2 + (-1) * d3 + (1) * d4 + (-1) * d5 + (1) * d6 + (-1) * d7 + (1) * d8 + (-1) * d9 + (1) * d10 + (-1) * d11 + (1) * d12) ((1) * d0 + (8) * d1 + (28) * d2 + (56) * d3 + (70) * d4 + (56) * d5 + (28) * d6 + (8) * d7 + (1) * d8) ((1) * d0 + (17) * d1 + (136) * d2 + (680) * d3 + (2380) * d4 + (6188) * d5 + (12376) * d6 + (19448) * d7 + (24310) * d8 + (24310) * d9 + (19448) * d10 + (12376) * d11 + (6188) * d12) 2 (by norm_num) (by norm_num) apdm1 rm1.2.2.2 r8.2.2.2 r17.2.2.2
  have apd0 : (3 : ℤ) ∣ ((1) * d0 + (18) * d1 + (153) * d2 + (816) * d3 + (3060) * d4 + (8568) * d5 + (18564) * d6 + (31824) * d7 + (43758) * d8 + (48620) * d9 + (43758) * d10 + (31824) * d11 + (18564) * d12) - 2 * ((1) * d0 + (9) * d1 + (36) * d2 + (84) * d3 + (126) * d4 + (126) * d5 + (84) * d6 + (36) * d7 + (9) * d8 + (1) * d9) + ((1) * d0) := ⟨((27) * d2 + (216) * d3 + (936) * d4 + (2772) * d5 + (6132) * d6 + (10584) * d7 + (14580) * d8 + (16206) * d9 + (14586) * d10 + (10608) * d11 + (6188) * d12), by ring⟩
  obtain ⟨kd0, hkd0⟩ := apStep ((1) * d0) ((1) * d0 + (9) * d1 + (36) * d2 + (84) * d3 + (126) * d4 + (126) * d5 + (84) * d6 + (36) * d7 + (9) * d8 + (1) * d9) ((1) * d0 + (18) * d1 + (153) * d2 + (816) * d3 + (3060) * d4 + (8568) * d5 + (18564) * d6 + (31824) * d7 + (43758) * d8 + (48620) * d9 + (43758) * d10 + (31824) * d11 + (18564) * d12) 2 (by norm_num) (by norm_num) apd0 r0.2.2.2 r9.2.2.2 r18.2.2.2
  have apd1 : (3 : ℤ) ∣ ((1) * d0 + (19) * d1 + (171) * d2 + (969) * d3 + (3876) * d4 + (11628) * d5 + (27132) * d6 + (50388) * d7 + (75582) * d8 + (92378) * d9 + (92378) * d10 + (75582) * d11 + (50388) * d12) - 2 * ((1) * d0 + (10) * d1 + (45) * d2 + (120) * d3 + (210) * d4 + (252) * d5 + (210) * d6 + (120) * d7 + (45) * d8 + (10) * d9 + (1) * d10) + ((1) * d0 + (1) * d1) := ⟨((27) * d2 + (243) * d3 + (1152) * d4 + (3708) * d5 + (8904) * d6 + (16716) * d7 + (25164) * d8 + (30786) * d9 + (30792) * d10 + (25194) * d11 + (16796) * d12), by ring⟩
  obtain ⟨kd1, hkd1⟩ := apStep ((1) * d0 + (1) * d1) ((1) * d0 + (10) * d1 + (45) * d2 + (120) * d3 + (210) * d4 + (252) * d5 + (210) * d6 + (120) * d7 + (45) * d8 + (10) * d9 + (1) * d10) ((1) * d0 + (19) * d1 + (171) * d2 + (969) * d3 + (3876) * d4 + (11628) * d5 + (27132) * d6 + (50388) * d7 + (75582) * d8 + (92378) * d9 + (92378) * d10 + (75582) * d11 + (50388) * d12) 1 (by norm_num) (by norm_num) apd1 r1.2.2.2 r10.2.2.2 r19.2.2.2
  have apd2 : (3 : ℤ) ∣ ((1) * d0 + (20) * d1 + (190) * d2 + (1140) * d3 + (4845) * d4 + (15504) * d5 + (38760) * d6 + (77520) * d7 + (125970) * d8 + (167960) * d9 + (184756) * d10 + (167960) * d11 + (125970) * d12) - 2 * ((1) * d0 + (11) * d1 + (55) * d2 + (165) * d3 + (330) * d4 + (462) * d5 + (462) * d6 + (330) * d7 + (165) * d8 + (55) * d9 + (11) * d10 + (1) * d11) + ((1) * d0 + (2) * d1 + (1) * d2) := ⟨((27) * d2 + (270) * d3 + (1395) * d4 + (4860) * d5 + (12612) * d6 + (25620) * d7 + (41880) * d8 + (55950) * d9 + (61578) * d10 + (55986) * d11 + (41990) * d12), by ring⟩
  obtain ⟨kd2, hkd2⟩ := apStep ((1) * d0 + (2) * d1 + (1) * d2) ((1) * d0 + (11) * d1 + (55) * d2 + (165) * d3 + (330) * d4 + (462) * d5 + (462) * d6 + (330) * d7 + (165) * d8 + (55) * d9 + (11) * d10 + (1) * d11) ((1) * d0 + (20) * d1 + (190) * d2 + (1140) * d3 + (4845) * d4 + (15504) * d5 + (38760) * d6 + (77520) * d7 + (125970) * d8 + (167960) * d9 + (184756) * d10 + (167960) * d11 + (125970) * d12) 1 (by norm_num) (by norm_num) apd2 r2.2.2.2 r11.2.2.2 r20.2.2.2
  obtain ⟨dm9, hdm9⟩ : ∃ m : ℤ, d9 = 3 * m := ⟨(1) * kd0 + (-3) * d1 + (-12) * d2 + (-28) * d3 + (-42) * d4 + (-42) * d5 + (-28) * d6 + (-12) * d7 + (-3) * d8, by linear_combination 1 * hkd0⟩
  obtain ⟨dm10, hdm10⟩ : ∃ m : ℤ, d10 = 3 * m := ⟨(1) * kd1 + (-3) * d1 + (-15) * d2 + (-40) * d3 + (-70) * d4 + (-84) * d5 + (-70) * d6 + (-40) * d7 + (-15) * d8 + (-10) * dm9, by linear_combination 1 * hkd1 + (-10) * hdm9⟩
  obtain ⟨dm11, hdm11⟩ : ∃ m : ℤ, d11 = 3 * m := ⟨(1) * kd2 + (-3) * d1 + (-18) * d2 + (-55) * d3 + (-110) * d4 + (-154) * d5 + (-154) * d6 + (-110) * d7 + (-55) * d8 + (-55) * dm9 + (-11) * dm10, by linear_combination 1 * hkd2 + (-55) * hdm9 + (-11) * hdm10⟩
  obtain ⟨dm12, hdm12⟩ : ∃ m : ℤ, d12 = 3 * m := ⟨(-1) * kdm1 + (3) * d1 + (9) * d2 + (19) * d3 + (23) * d4 + (19) * d5 + (9) * d6 + (3) * d7 + (1) * dm9 + (-1) * dm10 + (1) * dm11, by linear_combination -1 * hkdm1 + (1) * hdm9 + (-1) * hdm10 + (1) * hdm11⟩
  have hsum : (-1) * ((β 0).eval (0 : ℚ) ^ 3 + (β 1).eval (0 : ℚ) ^ 3 + (β 2).eval (0 : ℚ) ^ 3 + (β 3).eval (0 : ℚ) ^ 3) + (27) * ((β 0).eval (1 : ℚ) ^ 3 + (β 1).eval (1 : ℚ) ^ 3 + (β 2).eval (1 : ℚ) ^ 3 + (β 3).eval (1 : ℚ) ^ 3) + (-351) * ((β 0).eval (2 : ℚ) ^ 3 + (β 1).eval (2 : ℚ) ^ 3 + (β 2).eval (2 : ℚ) ^ 3 + (β 3).eval (2 : ℚ) ^ 3) + (2925) * ((β 0).eval (3 : ℚ) ^ 3 + (β 1).eval (3 : ℚ) ^ 3 + (β 2).eval (3 : ℚ) ^ 3 + (β 3).eval (3 : ℚ) ^ 3) + (-17550) * ((β 0).eval (4 : ℚ) ^ 3 + (β 1).eval (4 : ℚ) ^ 3 + (β 2).eval (4 : ℚ) ^ 3 + (β 3).eval (4 : ℚ) ^ 3) + (80730) * ((β 0).eval (5 : ℚ) ^ 3 + (β 1).eval (5 : ℚ) ^ 3 + (β 2).eval (5 : ℚ) ^ 3 + (β 3).eval (5 : ℚ) ^ 3) + (-296010) * ((β 0).eval (6 : ℚ) ^ 3 + (β 1).eval (6 : ℚ) ^ 3 + (β 2).eval (6 : ℚ) ^ 3 + (β 3).eval (6 : ℚ) ^ 3) + (888030) * ((β 0).eval (7 : ℚ) ^ 3 + (β 1).eval (7 : ℚ) ^ 3 + (β 2).eval (7 : ℚ) ^ 3 + (β 3).eval (7 : ℚ) ^ 3) + (-2220075) * ((β 0).eval (8 : ℚ) ^ 3 + (β 1).eval (8 : ℚ) ^ 3 + (β 2).eval (8 : ℚ) ^ 3 + (β 3).eval (8 : ℚ) ^ 3) + (4686825) * ((β 0).eval (9 : ℚ) ^ 3 + (β 1).eval (9 : ℚ) ^ 3 + (β 2).eval (9 : ℚ) ^ 3 + (β 3).eval (9 : ℚ) ^ 3) + (-8436285) * ((β 0).eval (10 : ℚ) ^ 3 + (β 1).eval (10 : ℚ) ^ 3 + (β 2).eval (10 : ℚ) ^ 3 + (β 3).eval (10 : ℚ) ^ 3) + (13037895) * ((β 0).eval (11 : ℚ) ^ 3 + (β 1).eval (11 : ℚ) ^ 3 + (β 2).eval (11 : ℚ) ^ 3 + (β 3).eval (11 : ℚ) ^ 3) + (-17383860) * ((β 0).eval (12 : ℚ) ^ 3 + (β 1).eval (12 : ℚ) ^ 3 + (β 2).eval (12 : ℚ) ^ 3 + (β 3).eval (12 : ℚ) ^ 3) + (20058300) * ((β 0).eval (13 : ℚ) ^ 3 + (β 1).eval (13 : ℚ) ^ 3 + (β 2).eval (13 : ℚ) ^ 3 + (β 3).eval (13 : ℚ) ^ 3) + (-20058300) * ((β 0).eval (14 : ℚ) ^ 3 + (β 1).eval (14 : ℚ) ^ 3 + (β 2).eval (14 : ℚ) ^ 3 + (β 3).eval (14 : ℚ) ^ 3) + (17383860) * ((β 0).eval (15 : ℚ) ^ 3 + (β 1).eval (15 : ℚ) ^ 3 + (β 2).eval (15 : ℚ) ^ 3 + (β 3).eval (15 : ℚ) ^ 3) + (-13037895) * ((β 0).eval (16 : ℚ) ^ 3 + (β 1).eval (16 : ℚ) ^ 3 + (β 2).eval (16 : ℚ) ^ 3 + (β 3).eval (16 : ℚ) ^ 3) + (8436285) * ((β 0).eval (17 : ℚ) ^ 3 + (β 1).eval (17 : ℚ) ^ 3 + (β 2).eval (17 : ℚ) ^ 3 + (β 3).eval (17 : ℚ) ^ 3) + (-4686825) * ((β 0).eval (18 : ℚ) ^ 3 + (β 1).eval (18 : ℚ) ^ 3 + (β 2).eval (18 : ℚ) ^ 3 + (β 3).eval (18 : ℚ) ^ 3) + (2220075) * ((β 0).eval (19 : ℚ) ^ 3 + (β 1).eval (19 : ℚ) ^ 3 + (β 2).eval (19 : ℚ) ^ 3 + (β 3).eval (19 : ℚ) ^ 3) + (-888030) * ((β 0).eval (20 : ℚ) ^ 3 + (β 1).eval (20 : ℚ) ^ 3 + (β 2).eval (20 : ℚ) ^ 3 + (β 3).eval (20 : ℚ) ^ 3) + (296010) * ((β 0).eval (21 : ℚ) ^ 3 + (β 1).eval (21 : ℚ) ^ 3 + (β 2).eval (21 : ℚ) ^ 3 + (β 3).eval (21 : ℚ) ^ 3) + (-80730) * ((β 0).eval (22 : ℚ) ^ 3 + (β 1).eval (22 : ℚ) ^ 3 + (β 2).eval (22 : ℚ) ^ 3 + (β 3).eval (22 : ℚ) ^ 3) + (17550) * ((β 0).eval (23 : ℚ) ^ 3 + (β 1).eval (23 : ℚ) ^ 3 + (β 2).eval (23 : ℚ) ^ 3 + (β 3).eval (23 : ℚ) ^ 3) + (-2925) * ((β 0).eval (24 : ℚ) ^ 3 + (β 1).eval (24 : ℚ) ^ 3 + (β 2).eval (24 : ℚ) ^ 3 + (β 3).eval (24 : ℚ) ^ 3) + (351) * ((β 0).eval (25 : ℚ) ^ 3 + (β 1).eval (25 : ℚ) ^ 3 + (β 2).eval (25 : ℚ) ^ 3 + (β 3).eval (25 : ℚ) ^ 3) + (-27) * ((β 0).eval (26 : ℚ) ^ 3 + (β 1).eval (26 : ℚ) ^ 3 + (β 2).eval (26 : ℚ) ^ 3 + (β 3).eval (26 : ℚ) ^ 3) + (1) * ((β 0).eval (27 : ℚ) ^ 3 + (β 1).eval (27 : ℚ) ^ 3 + (β 2).eval (27 : ℚ) ^ 3 + (β 3).eval (27 : ℚ) ^ 3) = 0 := by
    linear_combination (-1) * hz (0 : ℚ) + (27) * hz (1 : ℚ) + (-351) * hz (2 : ℚ) + (2925) * hz (3 : ℚ) + (-17550) * hz (4 : ℚ) + (80730) * hz (5 : ℚ) + (-296010) * hz (6 : ℚ) + (888030) * hz (7 : ℚ) + (-2220075) * hz (8 : ℚ) + (4686825) * hz (9 : ℚ) + (-8436285) * hz (10 : ℚ) + (13037895) * hz (11 : ℚ) + (-17383860) * hz (12 : ℚ) + (20058300) * hz (13 : ℚ) + (-20058300) * hz (14 : ℚ) + (17383860) * hz (15 : ℚ) + (-13037895) * hz (16 : ℚ) + (8436285) * hz (17 : ℚ) + (-4686825) * hz (18 : ℚ) + (2220075) * hz (19 : ℚ) + (-888030) * hz (20 : ℚ) + (296010) * hz (21 : ℚ) + (-80730) * hz (22 : ℚ) + (17550) * hz (23 : ℚ) + (-2925) * hz (24 : ℚ) + (351) * hz (25 : ℚ) + (-27) * hz (26 : ℚ) + (1) * hz (27 : ℚ)
  have hE27 : (Ea : ℚ) + Eb + Ec + Ed = 0 := by
    linear_combination hsum - hEa - hEb - hEc - hEd
  have hE27Z : Ea + Eb + Ec + Ed = 0 := by exact_mod_cast hE27
  obtain ⟨Qa, hQa⟩ := e27sub a0 a1 a2 a3 a4 a5 a6 a7 a8 am9 am10 am11 am12
  rw [ham9, ham10, ham11, ham12] at hEa2
  obtain ⟨Qb, hQb⟩ := e27sub b0 b1 b2 b3 b4 b5 b6 b7 b8 bm9 bm10 bm11 bm12
  rw [hbm9, hbm10, hbm11, hbm12] at hEb2
  obtain ⟨Qc, hQc⟩ := e27sub c0 c1 c2 c3 c4 c5 c6 c7 c8 cm9 cm10 cm11 cm12
  rw [hcm9, hcm10, hcm11, hcm12] at hEc2
  obtain ⟨Qd, hQd⟩ := e27sub d0 d1 d2 d3 d4 d5 d6 d7 d8 dm9 dm10 dm11 dm12
  rw [hdm9, hdm10, hdm11, hdm12] at hEd2
  have hcub : 81 * 75957810500 * (am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) + 243 * (Qa + Qb + Qc + Qd) = 0 := by
    linear_combination hE27Z - hEa2 - hEb2 - hEc2 - hEd2 - hQa - hQb - hQc - hQd
  obtain ⟨g0, hg0⟩ := cubeInt am9
  obtain ⟨g1, hg1⟩ := cubeInt bm9
  obtain ⟨g2, hg2⟩ := cubeInt cm9
  obtain ⟨g3, hg3⟩ := cubeInt dm9
  have h81 : 75957810500 * (am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) + 3 * (Qa + Qb + Qc + Qd) = 0 := by
    have h' : (81 : ℤ) * (75957810500 * (am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) + 3 * (Qa + Qb + Qc + Qd)) = 81 * 0 := by
      linear_combination hcub
    exact mul_left_cancel₀ (by norm_num) h'
  have hY : am9 + bm9 + cm9 + dm9 = 3 * ((am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) + (Qa + Qb + Qc + Qd)
      + 25319270166 * (am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) - (g0 + g1 + g2 + g3)) := by
    linear_combination (-1 : ℤ) * h81 - hg0 - hg1 - hg2 - hg3
  obtain ⟨x3a, hx3a⟩ := cubeInt ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3)
  obtain ⟨x6a, hx6a⟩ := cubeInt ((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6)
  obtain ⟨x3b, hx3b⟩ := cubeInt ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3)
  obtain ⟨x6b, hx6b⟩ := cubeInt ((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6)
  obtain ⟨x3c, hx3c⟩ := cubeInt ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3)
  obtain ⟨x6c, hx6c⟩ := cubeInt ((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6)
  obtain ⟨x3d, hx3d⟩ := cubeInt ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3)
  obtain ⟨x6d, hx6d⟩ := cubeInt ((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6)
  have hdiff : (((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6) - ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3)) + (((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6) - ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3)) + (((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6) - ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3)) + (((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6) - ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3)) = 3 * (P - (x6a + x6b + x6c + x6d) + (x3a + x3b + x3c + x3d)) := by
    linear_combination cs6 - cs3 - hx6a - hx6b - hx6c - hx6d + hx3a + hx3b + hx3c + hx3d
  have hd := congrArg (fun p : Polynomial ℚ => (derivative p).eval 0) hs
  simp only [derivative_sum, derivative_pow, derivative_add, derivative_mul, derivative_C,
    derivative_X, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_C, zero_mul, zero_add, mul_one,
    add_zero, Fin.sum_univ_four] at hd
  norm_num at hd
  rw [ea0, eb0, ec0, ed0] at hd
  have key : ((27720 * P : ℤ) : ℚ) = 3 * ((((1) * a0) : ℤ) : ℚ) ^ 2 * ((((27720) * a1 + (-13860) * a2 + (9240) * a3 + (-6930) * a4 + (5544) * a5 + (-4620) * a6 + (3960) * a7 + (-3465) * a8 + (3080) * a9 + (-2772) * a10 + (2520) * a11 + (-2310) * a12) : ℤ) : ℚ) + 3 * ((((1) * b0) : ℤ) : ℚ) ^ 2 * ((((27720) * b1 + (-13860) * b2 + (9240) * b3 + (-6930) * b4 + (5544) * b5 + (-4620) * b6 + (3960) * b7 + (-3465) * b8 + (3080) * b9 + (-2772) * b10 + (2520) * b11 + (-2310) * b12) : ℤ) : ℚ) + 3 * ((((1) * c0) : ℤ) : ℚ) ^ 2 * ((((27720) * c1 + (-13860) * c2 + (9240) * c3 + (-6930) * c4 + (5544) * c5 + (-4620) * c6 + (3960) * c7 + (-3465) * c8 + (3080) * c9 + (-2772) * c10 + (2520) * c11 + (-2310) * c12) : ℤ) : ℚ) + 3 * ((((1) * d0) : ℤ) : ℚ) ^ 2 * ((((27720) * d1 + (-13860) * d2 + (9240) * d3 + (-6930) * d4 + (5544) * d5 + (-4620) * d6 + (3960) * d7 + (-3465) * d8 + (3080) * d9 + (-2772) * d10 + (2520) * d11 + (-2310) * d12) : ℤ) : ℚ) := by
    push_cast
    push_cast at hd hda hdb hdc hdd
    linear_combination (-27720 : ℚ) * hd + 3 * ((1) * (a0 : ℚ)) ^ 2 * hda + 3 * ((1) * (b0 : ℚ)) ^ 2 * hdb + 3 * ((1) * (c0 : ℚ)) ^ 2 * hdc + 3 * ((1) * (d0 : ℚ)) ^ 2 * hdd
  have keyZ : 27720 * P = 3 * ((1) * a0) ^ 2 * ((27720) * a1 + (-13860) * a2 + (9240) * a3 + (-6930) * a4 + (5544) * a5 + (-4620) * a6 + (3960) * a7 + (-3465) * a8 + (3080) * a9 + (-2772) * a10 + (2520) * a11 + (-2310) * a12) + 3 * ((1) * b0) ^ 2 * ((27720) * b1 + (-13860) * b2 + (9240) * b3 + (-6930) * b4 + (5544) * b5 + (-4620) * b6 + (3960) * b7 + (-3465) * b8 + (3080) * b9 + (-2772) * b10 + (2520) * b11 + (-2310) * b12) + 3 * ((1) * c0) ^ 2 * ((27720) * c1 + (-13860) * c2 + (9240) * c3 + (-6930) * c4 + (5544) * c5 + (-4620) * c6 + (3960) * c7 + (-3465) * c8 + (3080) * c9 + (-2772) * c10 + (2520) * c11 + (-2310) * c12) + 3 * ((1) * d0) ^ 2 * ((27720) * d1 + (-13860) * d2 + (9240) * d3 + (-6930) * d4 + (5544) * d5 + (-4620) * d6 + (3960) * d7 + (-3465) * d8 + (3080) * d9 + (-2772) * d10 + (2520) * d11 + (-2310) * d12) := by exact_mod_cast key
  have hSa : ((27720) * a1 + (-13860) * a2 + (9240) * a3 + (-6930) * a4 + (5544) * a5 + (-4620) * a6 + (3960) * a7 + (-3465) * a8 + (3080) * a9 + (-2772) * a10 + (2520) * a11 + (-2310) * a12) = 9240 * (((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6) - ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3) + am9) + 9 * (((-13860) * a2 + (-18480) * a3 + (-16170) * a4 + (-5544) * a5 + (-1540) * a6 + (440) * a7 + (-385) * a8 + (-308) * a10 + (280) * a11) - 770 * am12) := by
    linear_combination 3080 * ham9 - 2310 * ham12
  obtain ⟨ta, hta⟩ := perIndex12 ((1) * a0) ((27720) * a1 + (-13860) * a2 + (9240) * a3 + (-6930) * a4 + (5544) * a5 + (-4620) * a6 + (3960) * a7 + (-3465) * a8 + (3080) * a9 + (-2772) * a10 + (2520) * a11 + (-2310) * a12) (((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6) - ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3) + am9) (((-13860) * a2 + (-18480) * a3 + (-16170) * a4 + (-5544) * a5 + (-1540) * a6 + (440) * a7 + (-385) * a8 + (-308) * a10 + (280) * a11) - 770 * am12) r0'.1 hSa
  have hSb : ((27720) * b1 + (-13860) * b2 + (9240) * b3 + (-6930) * b4 + (5544) * b5 + (-4620) * b6 + (3960) * b7 + (-3465) * b8 + (3080) * b9 + (-2772) * b10 + (2520) * b11 + (-2310) * b12) = 9240 * (((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6) - ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3) + bm9) + 9 * (((-13860) * b2 + (-18480) * b3 + (-16170) * b4 + (-5544) * b5 + (-1540) * b6 + (440) * b7 + (-385) * b8 + (-308) * b10 + (280) * b11) - 770 * bm12) := by
    linear_combination 3080 * hbm9 - 2310 * hbm12
  obtain ⟨tb, htb⟩ := perIndex12 ((1) * b0) ((27720) * b1 + (-13860) * b2 + (9240) * b3 + (-6930) * b4 + (5544) * b5 + (-4620) * b6 + (3960) * b7 + (-3465) * b8 + (3080) * b9 + (-2772) * b10 + (2520) * b11 + (-2310) * b12) (((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6) - ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3) + bm9) (((-13860) * b2 + (-18480) * b3 + (-16170) * b4 + (-5544) * b5 + (-1540) * b6 + (440) * b7 + (-385) * b8 + (-308) * b10 + (280) * b11) - 770 * bm12) r0'.2.1 hSb
  have hSc : ((27720) * c1 + (-13860) * c2 + (9240) * c3 + (-6930) * c4 + (5544) * c5 + (-4620) * c6 + (3960) * c7 + (-3465) * c8 + (3080) * c9 + (-2772) * c10 + (2520) * c11 + (-2310) * c12) = 9240 * (((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6) - ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3) + cm9) + 9 * (((-13860) * c2 + (-18480) * c3 + (-16170) * c4 + (-5544) * c5 + (-1540) * c6 + (440) * c7 + (-385) * c8 + (-308) * c10 + (280) * c11) - 770 * cm12) := by
    linear_combination 3080 * hcm9 - 2310 * hcm12
  obtain ⟨tc, htc⟩ := perIndex12 ((1) * c0) ((27720) * c1 + (-13860) * c2 + (9240) * c3 + (-6930) * c4 + (5544) * c5 + (-4620) * c6 + (3960) * c7 + (-3465) * c8 + (3080) * c9 + (-2772) * c10 + (2520) * c11 + (-2310) * c12) (((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6) - ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3) + cm9) (((-13860) * c2 + (-18480) * c3 + (-16170) * c4 + (-5544) * c5 + (-1540) * c6 + (440) * c7 + (-385) * c8 + (-308) * c10 + (280) * c11) - 770 * cm12) r0'.2.2.1 hSc
  have hSd : ((27720) * d1 + (-13860) * d2 + (9240) * d3 + (-6930) * d4 + (5544) * d5 + (-4620) * d6 + (3960) * d7 + (-3465) * d8 + (3080) * d9 + (-2772) * d10 + (2520) * d11 + (-2310) * d12) = 9240 * (((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6) - ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3) + dm9) + 9 * (((-13860) * d2 + (-18480) * d3 + (-16170) * d4 + (-5544) * d5 + (-1540) * d6 + (440) * d7 + (-385) * d8 + (-308) * d10 + (280) * d11) - 770 * dm12) := by
    linear_combination 3080 * hdm9 - 2310 * hdm12
  obtain ⟨td, htd⟩ := perIndex12 ((1) * d0) ((27720) * d1 + (-13860) * d2 + (9240) * d3 + (-6930) * d4 + (5544) * d5 + (-4620) * d6 + (3960) * d7 + (-3465) * d8 + (3080) * d9 + (-2772) * d10 + (2520) * d11 + (-2310) * d12) (((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6) - ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3) + dm9) (((-13860) * d2 + (-18480) * d3 + (-16170) * d4 + (-5544) * d5 + (-1540) * d6 + (440) * d7 + (-385) * d8 + (-308) * d10 + (280) * d11) - 770 * dm12) r0'.2.2.2 hSd
  have hfin : 27720 * P = 3 * ((9240 * (((1) * a0 + (6) * a1 + (15) * a2 + (20) * a3 + (15) * a4 + (6) * a5 + (1) * a6) - ((1) * a0 + (3) * a1 + (3) * a2 + (1) * a3) + am9) + 9 * ta) + (9240 * (((1) * b0 + (6) * b1 + (15) * b2 + (20) * b3 + (15) * b4 + (6) * b5 + (1) * b6) - ((1) * b0 + (3) * b1 + (3) * b2 + (1) * b3) + bm9) + 9 * tb) + (9240 * (((1) * c0 + (6) * c1 + (15) * c2 + (20) * c3 + (15) * c4 + (6) * c5 + (1) * c6) - ((1) * c0 + (3) * c1 + (3) * c2 + (1) * c3) + cm9) + 9 * tc) + (9240 * (((1) * d0 + (6) * d1 + (15) * d2 + (20) * d3 + (15) * d4 + (6) * d5 + (1) * d6) - ((1) * d0 + (3) * d1 + (3) * d2 + (1) * d3) + dm9) + 9 * td)) := by
    linear_combination keyZ + 3 * hta + 3 * htb + 3 * htc + 3 * htd
  have hlast : 9 * (3080 * P) = 9 * (9240 * ((P - (x6a + x6b + x6c + x6d) + (x3a + x3b + x3c + x3d)) + ((am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) + (Qa + Qb + Qc + Qd) + 25319270166 * (am9 ^ 3 + bm9 ^ 3 + cm9 ^ 3 + dm9 ^ 3) - (g0 + g1 + g2 + g3)))
      + 3 * (ta + tb + tc + td)) := by
    linear_combination hfin + 27720 * hdiff + 27720 * hY
  have hlast' := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) hlast
  have hd3 : (3 : ℤ) ∣ 3080 * P := by
    rw [hlast']
    exact dvd_add (dvd_mul_of_dvd_left (by norm_num) _) (dvd_mul_right 3 _)
  obtain ⟨z, hz3⟩ := hd3
  clear * - hz3 hP
  omega

theorem degreeTwelve (α : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hdeg : ∀ i, (α i).natDegree ≤ 12)
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ)) :
    (3 : ℤ) ∣ P := by
  by_contra hP
  have hu := sixthPow P hP
  set q : ℚ[X] := C ((P ^ 5 : ℤ) : ℚ) * X + C (((4 - Q) * P ^ 5 : ℤ) : ℚ) with hq
  refine coreTwelve (fun i => (α i).comp q) (P * P ^ 5) (P * ((4 - Q) * P ^ 5) + Q) ?_ ?_ ?_ ?_ ?_
  · intro i z
    obtain ⟨w, hw⟩ := hv i (P ^ 5 * z + (4 - Q) * P ^ 5)
    refine ⟨w, ?_⟩
    rw [← hw]
    simp only [hq, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    push_cast
    ring
  · intro i
    calc ((α i).comp q).natDegree ≤ (α i).natDegree * q.natDegree := natDegree_comp_le
      _ ≤ 12 * 1 := Nat.mul_le_mul (hdeg i) natDegree_linear_le
      _ = 12 := by norm_num
  · have h1 := congrArg (fun p : ℚ[X] => p.comp q) hs
    simp only [sum_comp, pow_comp] at h1
    show ∑ i : Fin 4, ((α i).comp q) ^ 3 = _
    rw [h1]
    simp only [hq, add_comp, mul_comp, C_comp, X_comp]
    push_cast
    simp only [C_add, C_mul, C_sub, C_pow]
    ring
  · have h : ((P * P ^ 5 : ℤ) : ZMod 9) = ((1 : ℤ) : ZMod 9) := by
      push_cast
      rw [← pow_succ']
      exact hu
    have h' := intModNine _ _ h
    simpa using h'
  · have h : ((P * ((4 - Q) * P ^ 5) + Q : ℤ) : ZMod 9) = ((4 : ℤ) : ZMod 9) := by
      push_cast
      have e : (P : ZMod 9) * ((4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 5) + (Q : ZMod 9) =
          (4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 6 + (Q : ZMod 9) := by ring
      rw [e, hu]
      ring
    have h' := intModNine _ _ h
    simpa using h'

theorem main : H1 → H2 → OMA.R_mo_446494_R2.H2 := by
  intro h1 h2 α P Q hval hden hsum
  by_cases hA : ∀ i : Fin 4, (α i).natDegree ≤ 12
  · exact degreeTwelve α P Q hval hA hsum
  · push Not at hA
    obtain ⟨i, hi⟩ := hA
    by_cases hB : ∀ i : Fin 4, (α i).natDegree ≤ 26
    · exact h1 α P Q hval hden hB ⟨i, by omega⟩ hsum
    · push Not at hB
      exact h2 α P Q hval hden hB hsum

end OMA.R_mo_446494_R2_H2_R1
