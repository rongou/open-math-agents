import OMAReductions.R_oeis_a072532_R1
import Mathlib

-- Proof of step oeis-a072532.R1.H1: the finite range 3 ≤ n ≤ 20 of oeis-a072532.R1.
-- Credit: @goldjoshua81-dev
-- Method: a(0..20) computed exactly (aS: the least k > 1 with k·a(m) − 1 prime, smaller k refuted by an
-- explicit factor); primality by norm_num below 10^8 and Lucas/Pratt certificates above; then omega.

namespace OMA.P_oeis_a072532_R1_H1

open OMA.S_oeis_a072532

theorem cov1 {r q e : ℕ} (hr : r.Prime) (hq : q.Prime) (h : r ∣ q ^ e) : r = q :=
  (Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h)

theorem bp188155531 : Nat.Prime 188155531 := by
  apply lucas_primality 188155531 (2 : ZMod 188155531)
  · reduce_mod_char
  intro r hr hd
  rw [show 188155531 - 1 = 2 ^ 1 * (3 ^ 2 * (5 ^ 1 * (43 ^ 1 * (48619 ^ 1)))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 5) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 43) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 48619) hd]; reduce_mod_char; decide
theorem bp2257866371 : Nat.Prime 2257866371 := by
  apply lucas_primality 2257866371 (2 : ZMod 2257866371)
  · reduce_mod_char
  intro r hr hd
  rw [show 2257866371 - 1 = 2 ^ 1 * (5 ^ 1 * (47 ^ 1 * (4803971 ^ 1))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 5) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 47) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 4803971) hd]; reduce_mod_char; decide
theorem bp76767456613 : Nat.Prime 76767456613 := by
  apply lucas_primality 76767456613 (14 : ZMod 76767456613)
  · reduce_mod_char
  intro r hr hd
  rw [show 76767456613 - 1 = 2 ^ 2 * (3 ^ 1 * (7 ^ 2 * (11 ^ 1 * (11868809 ^ 1)))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 7) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 11) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 11868809) hd]; reduce_mod_char; decide
theorem bp1535349132259 : Nat.Prime 1535349132259 := by
  apply lucas_primality 1535349132259 (2 : ZMod 1535349132259)
  · reduce_mod_char
  intro r hr hd
  rw [show 1535349132259 - 1 = 2 ^ 1 * (3 ^ 1 * (47 ^ 1 * (601 ^ 1 * (653 ^ 1 * (13873 ^ 1))))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 47) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 601) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 653) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 13873) hd]; reduce_mod_char; decide
theorem bp12282793058071 : Nat.Prime 12282793058071 := by
  apply lucas_primality 12282793058071 (3 : ZMod 12282793058071)
  · reduce_mod_char
  intro r hr hd
  rw [show 12282793058071 - 1 = 2 ^ 1 * (3 ^ 5 * (5 ^ 1 * (17 ^ 1 * (19 ^ 1 * (15649063 ^ 1))))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 5) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 17) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 19) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 15649063) hd]; reduce_mod_char; decide
theorem bp2701989307 : Nat.Prime 2701989307 := by
  apply lucas_primality 2701989307 (5 : ZMod 2701989307)
  · reduce_mod_char
  intro r hr hd
  rw [show 2701989307 - 1 = 2 ^ 1 * (3 ^ 3 * (37 ^ 1 * (1352347 ^ 1))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 37) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 1352347) hd]; reduce_mod_char; decide
theorem bp147393516696851 : Nat.Prime 147393516696851 := by
  apply lucas_primality 147393516696851 (2 : ZMod 147393516696851)
  · reduce_mod_char
  intro r hr hd
  rw [show 147393516696851 - 1 = 2 ^ 1 * (5 ^ 2 * (1091 ^ 1 * (2701989307 ^ 1))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 5) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 1091) h]; reduce_mod_char; decide
  · rw [cov1 hr bp2701989307 hd]; reduce_mod_char; decide
theorem bp11841078539 : Nat.Prime 11841078539 := by
  apply lucas_primality 11841078539 (2 : ZMod 11841078539)
  · reduce_mod_char
  intro r hr hd
  rw [show 11841078539 - 1 = 2 ^ 1 * (19087 ^ 1 * (310187 ^ 1)) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 19087) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 310187) hd]; reduce_mod_char; decide
theorem bp4127018467511827 : Nat.Prime 4127018467511827 := by
  apply lucas_primality 4127018467511827 (2 : ZMod 4127018467511827)
  · reduce_mod_char
  intro r hr hd
  rw [show 4127018467511827 - 1 = 2 ^ 1 * (3 ^ 2 * (17 ^ 2 * (67 ^ 1 * (11841078539 ^ 1)))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 17) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 67) h]; reduce_mod_char; decide
  · rw [cov1 hr bp11841078539 hd]; reduce_mod_char; decide
theorem bp268257877 : Nat.Prime 268257877 := by
  apply lucas_primality 268257877 (2 : ZMod 268257877)
  · reduce_mod_char
  intro r hr hd
  rw [show 268257877 - 1 = 2 ^ 2 * (3 ^ 1 * (467 ^ 1 * (47869 ^ 1))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 467) h]; reduce_mod_char; decide
  · rw [cov1 hr (by norm_num : Nat.Prime 47869) hd]; reduce_mod_char; decide
theorem bp107302480155307501 : Nat.Prime 107302480155307501 := by
  apply lucas_primality 107302480155307501 (2 : ZMod 107302480155307501)
  · reduce_mod_char
  intro r hr hd
  rw [show 107302480155307501 - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 4 * (7 ^ 1 * (19 ^ 1 * (401 ^ 1 * (268257877 ^ 1)))))) by norm_num] at hd
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 2) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 3) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 5) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 7) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 19) h]; reduce_mod_char; decide
  rcases hr.dvd_mul.1 hd with h | hd
  · rw [cov1 hr (by norm_num : Nat.Prime 401) h]; reduce_mod_char; decide
  · rw [cov1 hr bp268257877 hd]; reduce_mod_char; decide

theorem aS (m A v k0 : ℕ) (hA : a m = A) (hv : v.Prime) (hk : 1 < k0) (he : v = k0 * A - 1)
    (hlow : ∀ k, 1 < k → k < k0 → ¬ (k * A - 1).Prime) : a (m + 1) = v := by
  have h : a (m + 1) = sInf {p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, 1 < k ∧ p = k * a m - 1} := rfl
  rw [h, hA]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hv, k0, hk, he⟩
  · apply le_csInf
    · exact ⟨v, hv, k0, hk, he⟩
    rintro p ⟨hp, k, hk1, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hkk : k < k0 := by
      by_contra hc
      rw [not_lt] at hc
      have := Nat.sub_le_sub_right (Nat.mul_le_mul_right A hc) 1
      omega
    exact hlow k hk1 hkk hp

theorem a0 : a 0 = 1 := rfl

theorem a1 : a 1 = 2 :=
  aS 0 1 2 3 a0 (by norm_num : Nat.Prime 2) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · norm_num)
theorem a2 : a 2 = 3 :=
  aS 1 2 3 2 a1 (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) (by intro k h1 h2; omega)
theorem a3 : a 3 = 5 :=
  aS 2 3 5 2 a2 (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) (by intro k h1 h2; omega)
theorem a4 : a 4 = 19 :=
  aS 3 5 19 4 a3 (by norm_num : Nat.Prime 19) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a5 : a 5 = 37 :=
  aS 4 19 37 2 a4 (by norm_num : Nat.Prime 37) (by norm_num) (by norm_num) (by intro k h1 h2; omega)
theorem a6 : a 6 = 73 :=
  aS 5 37 73 2 a5 (by norm_num : Nat.Prime 73) (by norm_num) (by norm_num) (by intro k h1 h2; omega)
theorem a7 : a 7 = 1021 :=
  aS 6 73 1021 14 a6 (by norm_num : Nat.Prime 1021) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a8 : a 8 = 8167 :=
  aS 7 1021 8167 8 a7 (by norm_num : Nat.Prime 8167) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a9 : a 9 = 16333 :=
  aS 8 8167 16333 2 a8 (by norm_num : Nat.Prime 16333) (by norm_num) (by norm_num) (by intro k h1 h2; omega)
theorem a10 : a 10 = 326659 :=
  aS 9 16333 326659 20 a9 (by norm_num : Nat.Prime 326659) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 43) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 251) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a11 : a 11 = 3919907 :=
  aS 10 326659 3919907 12 a10 (by norm_num : Nat.Prime 3919907) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 197) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 53) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a12 : a 12 = 47038883 :=
  aS 11 3919907 47038883 12 a11 (by norm_num : Nat.Prime 47038883) (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a13 : a 13 = 188155531 :=
  aS 12 47038883 188155531 4 a12 bp188155531 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a14 : a 14 = 2257866371 :=
  aS 13 188155531 2257866371 12 a13 bp2257866371 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a15 : a 15 = 76767456613 :=
  aS 14 2257866371 76767456613 34 a14 bp76767456613 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 43) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 557) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 4391) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 231599) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a16 : a 16 = 1535349132259 :=
  aS 15 76767456613 1535349132259 20 a15 bp1535349132259 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 523) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 463) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 31151) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a17 : a 17 = 12282793058071 :=
  aS 16 1535349132259 12282793058071 8 a16 bp12282793058071 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a18 : a 18 = 147393516696851 :=
  aS 17 12282793058071 147393516696851 12 a17 bp147393516696851 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 218479) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a19 : a 19 = 4127018467511827 :=
  aS 18 147393516696851 4127018467511827 28 a18 bp4127018467511827 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 4019) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2887) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 26096449) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19885763) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))
theorem a20 : a 20 = 107302480155307501 :=
  aS 19 4127018467511827 107302480155307501 26 a19 bp107302480155307501 (by norm_num) (by norm_num) (by
  intro k h1 h2
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (m := 457) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 41) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 75833) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 251) (by norm_num) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by norm_num) (by norm_num) (by norm_num))

end OMA.P_oeis_a072532_R1_H1

open OMA.S_oeis_a072532 OMA.P_oeis_a072532_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a072532_R1.H1 := by
  intro n h1 h2 k hk
  interval_cases n
  · rw [show (3:ℕ) - 1 = 2 from rfl] at hk ⊢
    rw [a3, a2] at hk
    rw [a2]
    omega
  · rw [show (4:ℕ) - 1 = 3 from rfl] at hk ⊢
    rw [a4, a3] at hk
    rw [a3]
    omega
  · rw [show (5:ℕ) - 1 = 4 from rfl] at hk ⊢
    rw [a5, a4] at hk
    rw [a4]
    omega
  · rw [show (6:ℕ) - 1 = 5 from rfl] at hk ⊢
    rw [a6, a5] at hk
    rw [a5]
    omega
  · rw [show (7:ℕ) - 1 = 6 from rfl] at hk ⊢
    rw [a7, a6] at hk
    rw [a6]
    omega
  · rw [show (8:ℕ) - 1 = 7 from rfl] at hk ⊢
    rw [a8, a7] at hk
    rw [a7]
    omega
  · rw [show (9:ℕ) - 1 = 8 from rfl] at hk ⊢
    rw [a9, a8] at hk
    rw [a8]
    omega
  · rw [show (10:ℕ) - 1 = 9 from rfl] at hk ⊢
    rw [a10, a9] at hk
    rw [a9]
    omega
  · rw [show (11:ℕ) - 1 = 10 from rfl] at hk ⊢
    rw [a11, a10] at hk
    rw [a10]
    omega
  · rw [show (12:ℕ) - 1 = 11 from rfl] at hk ⊢
    rw [a12, a11] at hk
    rw [a11]
    omega
  · rw [show (13:ℕ) - 1 = 12 from rfl] at hk ⊢
    rw [a13, a12] at hk
    rw [a12]
    omega
  · rw [show (14:ℕ) - 1 = 13 from rfl] at hk ⊢
    rw [a14, a13] at hk
    rw [a13]
    omega
  · rw [show (15:ℕ) - 1 = 14 from rfl] at hk ⊢
    rw [a15, a14] at hk
    rw [a14]
    omega
  · rw [show (16:ℕ) - 1 = 15 from rfl] at hk ⊢
    rw [a16, a15] at hk
    rw [a15]
    omega
  · rw [show (17:ℕ) - 1 = 16 from rfl] at hk ⊢
    rw [a17, a16] at hk
    rw [a16]
    omega
  · rw [show (18:ℕ) - 1 = 17 from rfl] at hk ⊢
    rw [a18, a17] at hk
    rw [a17]
    omega
  · rw [show (19:ℕ) - 1 = 18 from rfl] at hk ⊢
    rw [a19, a18] at hk
    rw [a18]
    omega
  · rw [show (20:ℕ) - 1 = 19 from rfl] at hk ⊢
    rw [a20, a19] at hk
    rw [a19]
    omega
