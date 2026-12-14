import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2
import Mathlib
private abbrev cs : ℕ → ℕ := CollatzConjecture.collatzStep

/-! Stopping-time certificates: for `n = 4096 q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.C1135.sE {v w : ℕ} (h : v = 2 * w) : cs v = w := by
  subst h; simp [CollatzConjecture.collatzStep]

lemma OMA.C1135.sO {v w : ℕ} (h : v = 2 * w + 1) :
    cs v = 3 * v + 1 := by
  subst h
  have : ¬ Even (2 * w + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w
  simp [CollatzConjecture.collatzStep, this]

lemma OMA.C1135.d12_231 (n : ℕ) (h : n % 4096 = 231) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 231 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 231 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 694 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 231) (w := 2048 * q + 115) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 347 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 694) (w := 6144 * q + 347) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 1042 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 347) (w := 3072 * q + 173) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 521 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 1042) (w := 9216 * q + 521) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 1564 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 521) (w := 4608 * q + 260) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 782 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 1564) (w := 13824 * q + 782) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 391 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 782) (w := 6912 * q + 391) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 1174 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 391) (w := 3456 * q + 195) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 587 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 1174) (w := 10368 * q + 587) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 1762 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 587) (w := 5184 * q + 293) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 881 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 1762) (w := 15552 * q + 881) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 2644 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 881) (w := 7776 * q + 440) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 1322 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 2644) (w := 23328 * q + 1322) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 661 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 1322) (w := 11664 * q + 661) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 1984 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 661) (w := 5832 * q + 330) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 992 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 1984) (w := 17496 * q + 992) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 496 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 992) (w := 8748 * q + 496) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 248 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 496) (w := 4374 * q + 248) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 124 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 248) (w := 2187 * q + 124) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_383 (n : ℕ) (h : n % 4096 = 383) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 383 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 383 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 1150 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 383) (w := 2048 * q + 191) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 575 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 1150) (w := 6144 * q + 575) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 1726 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 575) (w := 3072 * q + 287) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 863 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 1726) (w := 9216 * q + 863) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 2590 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 863) (w := 4608 * q + 431) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 1295 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 2590) (w := 13824 * q + 1295) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 3886 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 1295) (w := 6912 * q + 647) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 1943 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 3886) (w := 20736 * q + 1943) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 5830 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 1943) (w := 10368 * q + 971) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 2915 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 5830) (w := 31104 * q + 2915) (by ring)]
    have e11 : cs^[11] n = 93312 * q + 8746 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 31104 * q + 2915) (w := 15552 * q + 1457) (by ring)]; ring
    have e12 : cs^[12] n = 46656 * q + 4373 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 93312 * q + 8746) (w := 46656 * q + 4373) (by ring)]
    have e13 : cs^[13] n = 139968 * q + 13120 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 46656 * q + 4373) (w := 23328 * q + 2186) (by ring)]; ring
    have e14 : cs^[14] n = 69984 * q + 6560 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 139968 * q + 13120) (w := 69984 * q + 6560) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 3280 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 6560) (w := 34992 * q + 3280) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 1640 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 3280) (w := 17496 * q + 1640) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 820 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 1640) (w := 8748 * q + 820) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 410 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 820) (w := 4374 * q + 410) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 205 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 410) (w := 2187 * q + 205) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_463 (n : ℕ) (h : n % 4096 = 463) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 463 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 463 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 1390 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 463) (w := 2048 * q + 231) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 695 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 1390) (w := 6144 * q + 695) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 2086 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 695) (w := 3072 * q + 347) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 1043 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 2086) (w := 9216 * q + 1043) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 3130 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 1043) (w := 4608 * q + 521) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 1565 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 3130) (w := 13824 * q + 1565) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 4696 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 1565) (w := 6912 * q + 782) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 2348 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 4696) (w := 20736 * q + 2348) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 1174 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 2348) (w := 10368 * q + 1174) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 587 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 1174) (w := 5184 * q + 587) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 1762 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 587) (w := 2592 * q + 293) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 881 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 1762) (w := 7776 * q + 881) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 2644 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 881) (w := 3888 * q + 440) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 1322 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 2644) (w := 11664 * q + 1322) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 661 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 1322) (w := 5832 * q + 661) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 1984 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 661) (w := 2916 * q + 330) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 992 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 1984) (w := 8748 * q + 992) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 496 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 992) (w := 4374 * q + 496) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 248 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 496) (w := 2187 * q + 248) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_615 (n : ℕ) (h : n % 4096 = 615) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 615 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 615 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 1846 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 615) (w := 2048 * q + 307) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 923 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 1846) (w := 6144 * q + 923) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 2770 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 923) (w := 3072 * q + 461) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 1385 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 2770) (w := 9216 * q + 1385) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 4156 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 1385) (w := 4608 * q + 692) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 2078 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 4156) (w := 13824 * q + 2078) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 1039 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 2078) (w := 6912 * q + 1039) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 3118 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 1039) (w := 3456 * q + 519) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 1559 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 3118) (w := 10368 * q + 1559) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 4678 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 1559) (w := 5184 * q + 779) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 2339 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 4678) (w := 15552 * q + 2339) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 7018 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 2339) (w := 7776 * q + 1169) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 3509 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 7018) (w := 23328 * q + 3509) (by ring)]
    have e14 : cs^[14] n = 69984 * q + 10528 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 23328 * q + 3509) (w := 11664 * q + 1754) (by ring)]; ring
    have e15 : cs^[15] n = 34992 * q + 5264 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 10528) (w := 34992 * q + 5264) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 2632 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 5264) (w := 17496 * q + 2632) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 1316 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 2632) (w := 8748 * q + 1316) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 658 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 1316) (w := 4374 * q + 658) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 329 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 658) (w := 2187 * q + 329) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_879 (n : ℕ) (h : n % 4096 = 879) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 879 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 879 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 2638 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 879) (w := 2048 * q + 439) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 1319 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 2638) (w := 6144 * q + 1319) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 3958 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 1319) (w := 3072 * q + 659) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 1979 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 3958) (w := 9216 * q + 1979) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 5938 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 1979) (w := 4608 * q + 989) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 2969 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 5938) (w := 13824 * q + 2969) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 8908 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 2969) (w := 6912 * q + 1484) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 4454 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 8908) (w := 20736 * q + 4454) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 2227 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 4454) (w := 10368 * q + 2227) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 6682 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 2227) (w := 5184 * q + 1113) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 3341 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 6682) (w := 15552 * q + 3341) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 10024 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 3341) (w := 7776 * q + 1670) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 5012 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 10024) (w := 23328 * q + 5012) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 2506 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 5012) (w := 11664 * q + 2506) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 1253 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 2506) (w := 5832 * q + 1253) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 3760 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 1253) (w := 2916 * q + 626) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 1880 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 3760) (w := 8748 * q + 1880) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 940 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 1880) (w := 4374 * q + 940) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 470 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 940) (w := 2187 * q + 470) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_935 (n : ℕ) (h : n % 4096 = 935) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 935 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 935 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 2806 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 935) (w := 2048 * q + 467) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 1403 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 2806) (w := 6144 * q + 1403) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 4210 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 1403) (w := 3072 * q + 701) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 2105 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 4210) (w := 9216 * q + 2105) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 6316 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 2105) (w := 4608 * q + 1052) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 3158 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 6316) (w := 13824 * q + 3158) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 1579 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 3158) (w := 6912 * q + 1579) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 4738 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 1579) (w := 3456 * q + 789) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 2369 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 4738) (w := 10368 * q + 2369) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 7108 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 2369) (w := 5184 * q + 1184) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 3554 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 7108) (w := 15552 * q + 3554) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 1777 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 3554) (w := 7776 * q + 1777) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 5332 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 1777) (w := 3888 * q + 888) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 2666 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 5332) (w := 11664 * q + 2666) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 1333 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 2666) (w := 5832 * q + 1333) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 4000 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 1333) (w := 2916 * q + 666) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 2000 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 4000) (w := 8748 * q + 2000) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1000 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 2000) (w := 4374 * q + 1000) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 500 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1000) (w := 2187 * q + 500) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1019 (n : ℕ) (h : n % 4096 = 1019) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1019 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1019 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 3058 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1019) (w := 2048 * q + 509) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 1529 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 3058) (w := 6144 * q + 1529) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 4588 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 1529) (w := 3072 * q + 764) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 2294 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 4588) (w := 9216 * q + 2294) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 1147 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 2294) (w := 4608 * q + 1147) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 3442 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 1147) (w := 2304 * q + 573) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 1721 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 3442) (w := 6912 * q + 1721) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 5164 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 1721) (w := 3456 * q + 860) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 2582 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 5164) (w := 10368 * q + 2582) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 1291 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 2582) (w := 5184 * q + 1291) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 3874 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 1291) (w := 2592 * q + 645) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 1937 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 3874) (w := 7776 * q + 1937) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 5812 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 1937) (w := 3888 * q + 968) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 2906 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 5812) (w := 11664 * q + 2906) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 1453 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 2906) (w := 5832 * q + 1453) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 4360 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 1453) (w := 2916 * q + 726) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 2180 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 4360) (w := 8748 * q + 2180) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1090 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 2180) (w := 4374 * q + 1090) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 545 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1090) (w := 2187 * q + 545) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1087 (n : ℕ) (h : n % 4096 = 1087) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1087 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1087 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 3262 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1087) (w := 2048 * q + 543) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 1631 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 3262) (w := 6144 * q + 1631) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 4894 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 1631) (w := 3072 * q + 815) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 2447 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 4894) (w := 9216 * q + 2447) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 7342 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 2447) (w := 4608 * q + 1223) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 3671 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 7342) (w := 13824 * q + 3671) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 11014 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 3671) (w := 6912 * q + 1835) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 5507 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 11014) (w := 20736 * q + 5507) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 16522 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 5507) (w := 10368 * q + 2753) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 8261 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 16522) (w := 31104 * q + 8261) (by ring)]
    have e11 : cs^[11] n = 93312 * q + 24784 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 31104 * q + 8261) (w := 15552 * q + 4130) (by ring)]; ring
    have e12 : cs^[12] n = 46656 * q + 12392 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 93312 * q + 24784) (w := 46656 * q + 12392) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 6196 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 12392) (w := 23328 * q + 6196) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 3098 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 6196) (w := 11664 * q + 3098) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 1549 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 3098) (w := 5832 * q + 1549) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 4648 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 1549) (w := 2916 * q + 774) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 2324 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 4648) (w := 8748 * q + 2324) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1162 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 2324) (w := 4374 * q + 1162) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 581 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1162) (w := 2187 * q + 581) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1231 (n : ℕ) (h : n % 4096 = 1231) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1231 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1231 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 3694 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1231) (w := 2048 * q + 615) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 1847 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 3694) (w := 6144 * q + 1847) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 5542 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 1847) (w := 3072 * q + 923) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 2771 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 5542) (w := 9216 * q + 2771) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 8314 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 2771) (w := 4608 * q + 1385) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 4157 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 8314) (w := 13824 * q + 4157) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 12472 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 4157) (w := 6912 * q + 2078) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 6236 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 12472) (w := 20736 * q + 6236) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 3118 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 6236) (w := 10368 * q + 3118) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 1559 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 3118) (w := 5184 * q + 1559) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 4678 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 1559) (w := 2592 * q + 779) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 2339 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 4678) (w := 7776 * q + 2339) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 7018 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 2339) (w := 3888 * q + 1169) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 3509 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 7018) (w := 11664 * q + 3509) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 10528 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 3509) (w := 5832 * q + 1754) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 5264 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 10528) (w := 17496 * q + 5264) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 2632 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 5264) (w := 8748 * q + 2632) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1316 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 2632) (w := 4374 * q + 1316) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 658 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1316) (w := 2187 * q + 658) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1435 (n : ℕ) (h : n % 4096 = 1435) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1435 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1435 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 4306 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1435) (w := 2048 * q + 717) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2153 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 4306) (w := 6144 * q + 2153) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 6460 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2153) (w := 3072 * q + 1076) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 3230 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 6460) (w := 9216 * q + 3230) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 1615 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 3230) (w := 4608 * q + 1615) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 4846 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 1615) (w := 2304 * q + 807) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 2423 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 4846) (w := 6912 * q + 2423) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 7270 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 2423) (w := 3456 * q + 1211) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 3635 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 7270) (w := 10368 * q + 3635) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 10906 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 3635) (w := 5184 * q + 1817) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 5453 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 10906) (w := 15552 * q + 5453) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 16360 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 5453) (w := 7776 * q + 2726) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 8180 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 16360) (w := 23328 * q + 8180) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 4090 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 8180) (w := 11664 * q + 4090) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 2045 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 4090) (w := 5832 * q + 2045) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 6136 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 2045) (w := 2916 * q + 1022) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 3068 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 6136) (w := 8748 * q + 3068) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1534 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3068) (w := 4374 * q + 1534) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 767 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1534) (w := 2187 * q + 767) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1647 (n : ℕ) (h : n % 4096 = 1647) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1647 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1647 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 4942 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1647) (w := 2048 * q + 823) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2471 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 4942) (w := 6144 * q + 2471) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 7414 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2471) (w := 3072 * q + 1235) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 3707 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 7414) (w := 9216 * q + 3707) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 11122 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 3707) (w := 4608 * q + 1853) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 5561 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 11122) (w := 13824 * q + 5561) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 16684 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 5561) (w := 6912 * q + 2780) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 8342 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 16684) (w := 20736 * q + 8342) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 4171 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 8342) (w := 10368 * q + 4171) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 12514 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 4171) (w := 5184 * q + 2085) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 6257 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 12514) (w := 15552 * q + 6257) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 18772 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 6257) (w := 7776 * q + 3128) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 9386 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 18772) (w := 23328 * q + 9386) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 4693 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 9386) (w := 11664 * q + 4693) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 14080 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 4693) (w := 5832 * q + 2346) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 7040 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 14080) (w := 17496 * q + 7040) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 3520 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 7040) (w := 8748 * q + 3520) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1760 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3520) (w := 4374 * q + 1760) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 880 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1760) (w := 2187 * q + 880) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1703 (n : ℕ) (h : n % 4096 = 1703) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1703 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1703 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 5110 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1703) (w := 2048 * q + 851) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2555 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 5110) (w := 6144 * q + 2555) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 7666 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2555) (w := 3072 * q + 1277) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 3833 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 7666) (w := 9216 * q + 3833) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 11500 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 3833) (w := 4608 * q + 1916) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 5750 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 11500) (w := 13824 * q + 5750) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 2875 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 5750) (w := 6912 * q + 2875) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 8626 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 2875) (w := 3456 * q + 1437) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 4313 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 8626) (w := 10368 * q + 4313) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 12940 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 4313) (w := 5184 * q + 2156) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 6470 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 12940) (w := 15552 * q + 6470) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 3235 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 6470) (w := 7776 * q + 3235) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 9706 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 3235) (w := 3888 * q + 1617) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 4853 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 9706) (w := 11664 * q + 4853) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 14560 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 4853) (w := 5832 * q + 2426) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 7280 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 14560) (w := 17496 * q + 7280) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 3640 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 7280) (w := 8748 * q + 3640) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1820 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3640) (w := 4374 * q + 1820) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 910 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1820) (w := 2187 * q + 910) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1787 (n : ℕ) (h : n % 4096 = 1787) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1787 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1787 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 5362 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1787) (w := 2048 * q + 893) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2681 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 5362) (w := 6144 * q + 2681) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 8044 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2681) (w := 3072 * q + 1340) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 4022 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 8044) (w := 9216 * q + 4022) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 2011 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 4022) (w := 4608 * q + 2011) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 6034 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 2011) (w := 2304 * q + 1005) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 3017 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 6034) (w := 6912 * q + 3017) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 9052 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 3017) (w := 3456 * q + 1508) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 4526 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 9052) (w := 10368 * q + 4526) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 2263 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 4526) (w := 5184 * q + 2263) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 6790 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 2263) (w := 2592 * q + 1131) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 3395 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 6790) (w := 7776 * q + 3395) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 10186 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 3395) (w := 3888 * q + 1697) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 5093 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 10186) (w := 11664 * q + 5093) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 15280 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 5093) (w := 5832 * q + 2546) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 7640 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 15280) (w := 17496 * q + 7640) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 3820 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 7640) (w := 8748 * q + 3820) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1910 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3820) (w := 4374 * q + 1910) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 955 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1910) (w := 2187 * q + 955) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1823 (n : ℕ) (h : n % 4096 = 1823) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1823 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1823 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 5470 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1823) (w := 2048 * q + 911) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2735 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 5470) (w := 6144 * q + 2735) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 8206 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2735) (w := 3072 * q + 1367) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 4103 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 8206) (w := 9216 * q + 4103) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 12310 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 4103) (w := 4608 * q + 2051) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 6155 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 12310) (w := 13824 * q + 6155) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 18466 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 6155) (w := 6912 * q + 3077) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 9233 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 18466) (w := 20736 * q + 9233) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 27700 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 9233) (w := 10368 * q + 4616) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 13850 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 27700) (w := 31104 * q + 13850) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 6925 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 13850) (w := 15552 * q + 6925) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 20776 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 6925) (w := 7776 * q + 3462) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 10388 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 20776) (w := 23328 * q + 10388) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 5194 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 10388) (w := 11664 * q + 5194) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 2597 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 5194) (w := 5832 * q + 2597) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 7792 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 2597) (w := 2916 * q + 1298) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 3896 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 7792) (w := 8748 * q + 3896) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1948 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3896) (w := 4374 * q + 1948) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 974 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1948) (w := 2187 * q + 974) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_1855 (n : ℕ) (h : n % 4096 = 1855) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1855 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 1855 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 5566 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 1855) (w := 2048 * q + 927) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 2783 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 5566) (w := 6144 * q + 2783) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 8350 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 2783) (w := 3072 * q + 1391) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 4175 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 8350) (w := 9216 * q + 4175) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 12526 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 4175) (w := 4608 * q + 2087) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 6263 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 12526) (w := 13824 * q + 6263) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 18790 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 6263) (w := 6912 * q + 3131) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 9395 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 18790) (w := 20736 * q + 9395) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 28186 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 9395) (w := 10368 * q + 4697) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 14093 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 28186) (w := 31104 * q + 14093) (by ring)]
    have e11 : cs^[11] n = 93312 * q + 42280 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 31104 * q + 14093) (w := 15552 * q + 7046) (by ring)]; ring
    have e12 : cs^[12] n = 46656 * q + 21140 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 93312 * q + 42280) (w := 46656 * q + 21140) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 10570 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 21140) (w := 23328 * q + 10570) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 5285 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 10570) (w := 11664 * q + 5285) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 15856 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 5285) (w := 5832 * q + 2642) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 7928 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 15856) (w := 17496 * q + 7928) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 3964 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 7928) (w := 8748 * q + 3964) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 1982 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 3964) (w := 4374 * q + 1982) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 991 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 1982) (w := 2187 * q + 991) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2031 (n : ℕ) (h : n % 4096 = 2031) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2031 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2031 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 6094 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2031) (w := 2048 * q + 1015) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3047 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 6094) (w := 6144 * q + 3047) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 9142 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3047) (w := 3072 * q + 1523) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 4571 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 9142) (w := 9216 * q + 4571) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 13714 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 4571) (w := 4608 * q + 2285) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 6857 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 13714) (w := 13824 * q + 6857) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 20572 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 6857) (w := 6912 * q + 3428) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 10286 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 20572) (w := 20736 * q + 10286) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 5143 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 10286) (w := 10368 * q + 5143) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 15430 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 5143) (w := 5184 * q + 2571) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 7715 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 15430) (w := 15552 * q + 7715) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 23146 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 7715) (w := 7776 * q + 3857) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 11573 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 23146) (w := 23328 * q + 11573) (by ring)]
    have e14 : cs^[14] n = 69984 * q + 34720 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 23328 * q + 11573) (w := 11664 * q + 5786) (by ring)]; ring
    have e15 : cs^[15] n = 34992 * q + 17360 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 34720) (w := 34992 * q + 17360) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 8680 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 17360) (w := 17496 * q + 8680) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 4340 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 8680) (w := 8748 * q + 4340) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2170 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 4340) (w := 4374 * q + 2170) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1085 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2170) (w := 2187 * q + 1085) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2203 (n : ℕ) (h : n % 4096 = 2203) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2203 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2203 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 6610 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2203) (w := 2048 * q + 1101) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3305 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 6610) (w := 6144 * q + 3305) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 9916 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3305) (w := 3072 * q + 1652) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 4958 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 9916) (w := 9216 * q + 4958) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 2479 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 4958) (w := 4608 * q + 2479) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 7438 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 2479) (w := 2304 * q + 1239) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 3719 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 7438) (w := 6912 * q + 3719) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 11158 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 3719) (w := 3456 * q + 1859) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 5579 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 11158) (w := 10368 * q + 5579) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 16738 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 5579) (w := 5184 * q + 2789) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 8369 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 16738) (w := 15552 * q + 8369) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 25108 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 8369) (w := 7776 * q + 4184) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 12554 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 25108) (w := 23328 * q + 12554) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 6277 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 12554) (w := 11664 * q + 6277) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 18832 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 6277) (w := 5832 * q + 3138) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 9416 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 18832) (w := 17496 * q + 9416) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 4708 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 9416) (w := 8748 * q + 4708) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2354 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 4708) (w := 4374 * q + 2354) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1177 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2354) (w := 2187 * q + 1177) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2239 (n : ℕ) (h : n % 4096 = 2239) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2239 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2239 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 6718 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2239) (w := 2048 * q + 1119) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3359 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 6718) (w := 6144 * q + 3359) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 10078 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3359) (w := 3072 * q + 1679) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 5039 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 10078) (w := 9216 * q + 5039) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 15118 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 5039) (w := 4608 * q + 2519) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 7559 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 15118) (w := 13824 * q + 7559) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 22678 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 7559) (w := 6912 * q + 3779) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 11339 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 22678) (w := 20736 * q + 11339) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 34018 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 11339) (w := 10368 * q + 5669) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 17009 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 34018) (w := 31104 * q + 17009) (by ring)]
    have e11 : cs^[11] n = 93312 * q + 51028 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 31104 * q + 17009) (w := 15552 * q + 8504) (by ring)]; ring
    have e12 : cs^[12] n = 46656 * q + 25514 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 93312 * q + 51028) (w := 46656 * q + 25514) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 12757 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 25514) (w := 23328 * q + 12757) (by ring)]
    have e14 : cs^[14] n = 69984 * q + 38272 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 23328 * q + 12757) (w := 11664 * q + 6378) (by ring)]; ring
    have e15 : cs^[15] n = 34992 * q + 19136 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 38272) (w := 34992 * q + 19136) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 9568 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 19136) (w := 17496 * q + 9568) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 4784 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 9568) (w := 8748 * q + 4784) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2392 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 4784) (w := 4374 * q + 2392) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1196 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2392) (w := 2187 * q + 1196) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2351 (n : ℕ) (h : n % 4096 = 2351) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2351 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2351 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 7054 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2351) (w := 2048 * q + 1175) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3527 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 7054) (w := 6144 * q + 3527) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 10582 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3527) (w := 3072 * q + 1763) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 5291 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 10582) (w := 9216 * q + 5291) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 15874 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 5291) (w := 4608 * q + 2645) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 7937 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 15874) (w := 13824 * q + 7937) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 23812 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 7937) (w := 6912 * q + 3968) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 11906 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 23812) (w := 20736 * q + 11906) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 5953 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 11906) (w := 10368 * q + 5953) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 17860 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 5953) (w := 5184 * q + 2976) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 8930 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 17860) (w := 15552 * q + 8930) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 4465 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 8930) (w := 7776 * q + 4465) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 13396 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 4465) (w := 3888 * q + 2232) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 6698 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 13396) (w := 11664 * q + 6698) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 3349 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 6698) (w := 5832 * q + 3349) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 10048 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 3349) (w := 2916 * q + 1674) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 5024 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 10048) (w := 8748 * q + 5024) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2512 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 5024) (w := 4374 * q + 2512) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1256 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2512) (w := 2187 * q + 1256) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2587 (n : ℕ) (h : n % 4096 = 2587) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2587 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2587 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 7762 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2587) (w := 2048 * q + 1293) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3881 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 7762) (w := 6144 * q + 3881) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 11644 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3881) (w := 3072 * q + 1940) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 5822 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 11644) (w := 9216 * q + 5822) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 2911 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 5822) (w := 4608 * q + 2911) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 8734 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 2911) (w := 2304 * q + 1455) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 4367 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 8734) (w := 6912 * q + 4367) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 13102 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 4367) (w := 3456 * q + 2183) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 6551 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 13102) (w := 10368 * q + 6551) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 19654 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 6551) (w := 5184 * q + 3275) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 9827 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 19654) (w := 15552 * q + 9827) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 29482 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 9827) (w := 7776 * q + 4913) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 14741 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 29482) (w := 23328 * q + 14741) (by ring)]
    have e14 : cs^[14] n = 69984 * q + 44224 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 23328 * q + 14741) (w := 11664 * q + 7370) (by ring)]; ring
    have e15 : cs^[15] n = 34992 * q + 22112 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 44224) (w := 34992 * q + 22112) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 11056 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 22112) (w := 17496 * q + 11056) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 5528 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 11056) (w := 8748 * q + 5528) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2764 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 5528) (w := 4374 * q + 2764) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1382 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2764) (w := 2187 * q + 1382) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2591 (n : ℕ) (h : n % 4096 = 2591) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2591 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2591 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 7774 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2591) (w := 2048 * q + 1295) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 3887 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 7774) (w := 6144 * q + 3887) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 11662 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 3887) (w := 3072 * q + 1943) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 5831 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 11662) (w := 9216 * q + 5831) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 17494 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 5831) (w := 4608 * q + 2915) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 8747 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 17494) (w := 13824 * q + 8747) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 26242 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 8747) (w := 6912 * q + 4373) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 13121 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 26242) (w := 20736 * q + 13121) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 39364 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 13121) (w := 10368 * q + 6560) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 19682 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 39364) (w := 31104 * q + 19682) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 9841 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 19682) (w := 15552 * q + 9841) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 29524 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 9841) (w := 7776 * q + 4920) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 14762 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 29524) (w := 23328 * q + 14762) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 7381 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 14762) (w := 11664 * q + 7381) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 22144 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 7381) (w := 5832 * q + 3690) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 11072 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 22144) (w := 17496 * q + 11072) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 5536 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 11072) (w := 8748 * q + 5536) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 2768 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 5536) (w := 4374 * q + 2768) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1384 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 2768) (w := 2187 * q + 1384) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2907 (n : ℕ) (h : n % 4096 = 2907) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2907 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2907 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 8722 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2907) (w := 2048 * q + 1453) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 4361 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 8722) (w := 6144 * q + 4361) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 13084 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 4361) (w := 3072 * q + 2180) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 6542 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 13084) (w := 9216 * q + 6542) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 3271 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 6542) (w := 4608 * q + 3271) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 9814 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 3271) (w := 2304 * q + 1635) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 4907 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 9814) (w := 6912 * q + 4907) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 14722 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 4907) (w := 3456 * q + 2453) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 7361 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 14722) (w := 10368 * q + 7361) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 22084 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 7361) (w := 5184 * q + 3680) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 11042 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 22084) (w := 15552 * q + 11042) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 5521 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 11042) (w := 7776 * q + 5521) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 16564 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 5521) (w := 3888 * q + 2760) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 8282 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 16564) (w := 11664 * q + 8282) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 4141 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 8282) (w := 5832 * q + 4141) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 12424 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 4141) (w := 2916 * q + 2070) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 6212 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 12424) (w := 8748 * q + 6212) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3106 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 6212) (w := 4374 * q + 3106) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1553 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3106) (w := 2187 * q + 1553) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_2975 (n : ℕ) (h : n % 4096 = 2975) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2975 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 2975 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 8926 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 2975) (w := 2048 * q + 1487) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 4463 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 8926) (w := 6144 * q + 4463) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 13390 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 4463) (w := 3072 * q + 2231) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 6695 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 13390) (w := 9216 * q + 6695) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 20086 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 6695) (w := 4608 * q + 3347) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 10043 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 20086) (w := 13824 * q + 10043) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 30130 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 10043) (w := 6912 * q + 5021) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 15065 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 30130) (w := 20736 * q + 15065) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 45196 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 15065) (w := 10368 * q + 7532) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 22598 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 45196) (w := 31104 * q + 22598) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 11299 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 22598) (w := 15552 * q + 11299) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 33898 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 11299) (w := 7776 * q + 5649) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 16949 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 33898) (w := 23328 * q + 16949) (by ring)]
    have e14 : cs^[14] n = 69984 * q + 50848 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 23328 * q + 16949) (w := 11664 * q + 8474) (by ring)]; ring
    have e15 : cs^[15] n = 34992 * q + 25424 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 69984 * q + 50848) (w := 34992 * q + 25424) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 12712 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 25424) (w := 17496 * q + 12712) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 6356 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 12712) (w := 8748 * q + 6356) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3178 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 6356) (w := 4374 * q + 3178) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1589 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3178) (w := 2187 * q + 1589) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3119 (n : ℕ) (h : n % 4096 = 3119) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3119 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3119 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 9358 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3119) (w := 2048 * q + 1559) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 4679 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 9358) (w := 6144 * q + 4679) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 14038 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 4679) (w := 3072 * q + 2339) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 7019 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 14038) (w := 9216 * q + 7019) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 21058 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 7019) (w := 4608 * q + 3509) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 10529 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 21058) (w := 13824 * q + 10529) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 31588 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 10529) (w := 6912 * q + 5264) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 15794 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 31588) (w := 20736 * q + 15794) (by ring)]
    have e9 : cs^[9] n = 10368 * q + 7897 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 15794) (w := 10368 * q + 7897) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 23692 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 7897) (w := 5184 * q + 3948) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 11846 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 23692) (w := 15552 * q + 11846) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 5923 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 11846) (w := 7776 * q + 5923) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 17770 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 5923) (w := 3888 * q + 2961) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 8885 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 17770) (w := 11664 * q + 8885) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 26656 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 8885) (w := 5832 * q + 4442) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 13328 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 26656) (w := 17496 * q + 13328) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 6664 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 13328) (w := 8748 * q + 6664) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3332 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 6664) (w := 4374 * q + 3332) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1666 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3332) (w := 2187 * q + 1666) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3143 (n : ℕ) (h : n % 4096 = 3143) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3143 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3143 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 9430 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3143) (w := 2048 * q + 1571) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 4715 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 9430) (w := 6144 * q + 4715) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 14146 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 4715) (w := 3072 * q + 2357) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 7073 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 14146) (w := 9216 * q + 7073) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 21220 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 7073) (w := 4608 * q + 3536) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 10610 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 21220) (w := 13824 * q + 10610) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 5305 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 10610) (w := 6912 * q + 5305) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 15916 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 5305) (w := 3456 * q + 2652) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 7958 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 15916) (w := 10368 * q + 7958) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 3979 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 7958) (w := 5184 * q + 3979) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 11938 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 3979) (w := 2592 * q + 1989) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 5969 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 11938) (w := 7776 * q + 5969) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 17908 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 5969) (w := 3888 * q + 2984) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 8954 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 17908) (w := 11664 * q + 8954) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 4477 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 8954) (w := 5832 * q + 4477) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 13432 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 4477) (w := 2916 * q + 2238) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 6716 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 13432) (w := 8748 * q + 6716) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3358 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 6716) (w := 4374 * q + 3358) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1679 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3358) (w := 2187 * q + 1679) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3295 (n : ℕ) (h : n % 4096 = 3295) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3295 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3295 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 9886 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3295) (w := 2048 * q + 1647) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 4943 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 9886) (w := 6144 * q + 4943) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 14830 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 4943) (w := 3072 * q + 2471) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 7415 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 14830) (w := 9216 * q + 7415) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 22246 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 7415) (w := 4608 * q + 3707) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 11123 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 22246) (w := 13824 * q + 11123) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 33370 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 11123) (w := 6912 * q + 5561) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 16685 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 33370) (w := 20736 * q + 16685) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 50056 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 16685) (w := 10368 * q + 8342) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 25028 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 50056) (w := 31104 * q + 25028) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 12514 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 25028) (w := 15552 * q + 12514) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 6257 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 12514) (w := 7776 * q + 6257) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 18772 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 6257) (w := 3888 * q + 3128) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 9386 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 18772) (w := 11664 * q + 9386) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 4693 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 9386) (w := 5832 * q + 4693) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 14080 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 4693) (w := 2916 * q + 2346) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 7040 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 14080) (w := 8748 * q + 7040) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3520 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 7040) (w := 4374 * q + 3520) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1760 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3520) (w := 2187 * q + 1760) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3559 (n : ℕ) (h : n % 4096 = 3559) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3559 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3559 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 10678 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3559) (w := 2048 * q + 1779) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 5339 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 10678) (w := 6144 * q + 5339) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 16018 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 5339) (w := 3072 * q + 2669) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 8009 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 16018) (w := 9216 * q + 8009) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 24028 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 8009) (w := 4608 * q + 4004) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 12014 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 24028) (w := 13824 * q + 12014) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 6007 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 12014) (w := 6912 * q + 6007) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 18022 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 6007) (w := 3456 * q + 3003) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 9011 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 18022) (w := 10368 * q + 9011) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 27034 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 9011) (w := 5184 * q + 4505) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 13517 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 27034) (w := 15552 * q + 13517) (by ring)]
    have e12 : cs^[12] n = 46656 * q + 40552 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 15552 * q + 13517) (w := 7776 * q + 6758) (by ring)]; ring
    have e13 : cs^[13] n = 23328 * q + 20276 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 46656 * q + 40552) (w := 23328 * q + 20276) (by ring)]
    have e14 : cs^[14] n = 11664 * q + 10138 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 20276) (w := 11664 * q + 10138) (by ring)]
    have e15 : cs^[15] n = 5832 * q + 5069 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 11664 * q + 10138) (w := 5832 * q + 5069) (by ring)]
    have e16 : cs^[16] n = 17496 * q + 15208 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 5832 * q + 5069) (w := 2916 * q + 2534) (by ring)]; ring
    have e17 : cs^[17] n = 8748 * q + 7604 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 15208) (w := 8748 * q + 7604) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3802 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 7604) (w := 4374 * q + 3802) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1901 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3802) (w := 2187 * q + 1901) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3675 (n : ℕ) (h : n % 4096 = 3675) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3675 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3675 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 11026 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3675) (w := 2048 * q + 1837) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 5513 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 11026) (w := 6144 * q + 5513) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 16540 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 5513) (w := 3072 * q + 2756) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 8270 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 16540) (w := 9216 * q + 8270) (by ring)]
    have e5 : cs^[5] n = 4608 * q + 4135 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 9216 * q + 8270) (w := 4608 * q + 4135) (by ring)]
    have e6 : cs^[6] n = 13824 * q + 12406 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 4608 * q + 4135) (w := 2304 * q + 2067) (by ring)]; ring
    have e7 : cs^[7] n = 6912 * q + 6203 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 12406) (w := 6912 * q + 6203) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 18610 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 6203) (w := 3456 * q + 3101) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 9305 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 18610) (w := 10368 * q + 9305) (by ring)]
    have e10 : cs^[10] n = 31104 * q + 27916 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 10368 * q + 9305) (w := 5184 * q + 4652) (by ring)]; ring
    have e11 : cs^[11] n = 15552 * q + 13958 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 27916) (w := 15552 * q + 13958) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 6979 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 13958) (w := 7776 * q + 6979) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 20938 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 6979) (w := 3888 * q + 3489) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 10469 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 20938) (w := 11664 * q + 10469) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 31408 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 10469) (w := 5832 * q + 5234) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 15704 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 31408) (w := 17496 * q + 15704) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 7852 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 15704) (w := 8748 * q + 7852) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 3926 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 7852) (w := 4374 * q + 3926) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 1963 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 3926) (w := 2187 * q + 1963) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_3911 (n : ℕ) (h : n % 4096 = 3911) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3911 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 3911 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 11734 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 3911) (w := 2048 * q + 1955) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 5867 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 11734) (w := 6144 * q + 5867) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 17602 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 5867) (w := 3072 * q + 2933) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 8801 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 17602) (w := 9216 * q + 8801) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 26404 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 8801) (w := 4608 * q + 4400) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 13202 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 26404) (w := 13824 * q + 13202) (by ring)]
    have e7 : cs^[7] n = 6912 * q + 6601 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 13824 * q + 13202) (w := 6912 * q + 6601) (by ring)]
    have e8 : cs^[8] n = 20736 * q + 19804 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 6912 * q + 6601) (w := 3456 * q + 3300) (by ring)]; ring
    have e9 : cs^[9] n = 10368 * q + 9902 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 20736 * q + 19804) (w := 10368 * q + 9902) (by ring)]
    have e10 : cs^[10] n = 5184 * q + 4951 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 10368 * q + 9902) (w := 5184 * q + 4951) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 14854 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 5184 * q + 4951) (w := 2592 * q + 2475) (by ring)]; ring
    have e12 : cs^[12] n = 7776 * q + 7427 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 14854) (w := 7776 * q + 7427) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 22282 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 7427) (w := 3888 * q + 3713) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 11141 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 22282) (w := 11664 * q + 11141) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 33424 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 11141) (w := 5832 * q + 5570) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 16712 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 33424) (w := 17496 * q + 16712) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 8356 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 16712) (w := 8748 * q + 8356) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 4178 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 8356) (w := 4374 * q + 4178) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 2089 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 4178) (w := 2187 * q + 2089) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.C1135.d12_4063 (n : ℕ) (h : n % 4096 = 4063) :
    ∃ k : ℕ, cs^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 4063 := ⟨n / 4096, by omega⟩
  · have e0 : cs^[0] n = 4096 * q + 4063 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : cs^[1] n = 12288 * q + 12190 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 4096 * q + 4063) (w := 2048 * q + 2031) (by ring)]; ring
    have e2 : cs^[2] n = 6144 * q + 6095 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 12288 * q + 12190) (w := 6144 * q + 6095) (by ring)]
    have e3 : cs^[3] n = 18432 * q + 18286 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 6144 * q + 6095) (w := 3072 * q + 3047) (by ring)]; ring
    have e4 : cs^[4] n = 9216 * q + 9143 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 18432 * q + 18286) (w := 9216 * q + 9143) (by ring)]
    have e5 : cs^[5] n = 27648 * q + 27430 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 9216 * q + 9143) (w := 4608 * q + 4571) (by ring)]; ring
    have e6 : cs^[6] n = 13824 * q + 13715 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 27648 * q + 27430) (w := 13824 * q + 13715) (by ring)]
    have e7 : cs^[7] n = 41472 * q + 41146 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 13824 * q + 13715) (w := 6912 * q + 6857) (by ring)]; ring
    have e8 : cs^[8] n = 20736 * q + 20573 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 41472 * q + 41146) (w := 20736 * q + 20573) (by ring)]
    have e9 : cs^[9] n = 62208 * q + 61720 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 20736 * q + 20573) (w := 10368 * q + 10286) (by ring)]; ring
    have e10 : cs^[10] n = 31104 * q + 30860 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 62208 * q + 61720) (w := 31104 * q + 30860) (by ring)]
    have e11 : cs^[11] n = 15552 * q + 15430 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 31104 * q + 30860) (w := 15552 * q + 15430) (by ring)]
    have e12 : cs^[12] n = 7776 * q + 7715 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 15552 * q + 15430) (w := 7776 * q + 7715) (by ring)]
    have e13 : cs^[13] n = 23328 * q + 23146 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 7776 * q + 7715) (w := 3888 * q + 3857) (by ring)]; ring
    have e14 : cs^[14] n = 11664 * q + 11573 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 23328 * q + 23146) (w := 11664 * q + 11573) (by ring)]
    have e15 : cs^[15] n = 34992 * q + 34720 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 11664 * q + 11573) (w := 5832 * q + 5786) (by ring)]; ring
    have e16 : cs^[16] n = 17496 * q + 17360 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 34992 * q + 34720) (w := 17496 * q + 17360) (by ring)]
    have e17 : cs^[17] n = 8748 * q + 8680 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 17496 * q + 17360) (w := 8748 * q + 8680) (by ring)]
    have e18 : cs^[18] n = 4374 * q + 4340 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 8748 * q + 8680) (w := 4374 * q + 4340) (by ring)]
    have e19 : cs^[19] n = 2187 * q + 2170 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 4374 * q + 4340) (w := 2187 * q + 2170) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H2 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.C1135.d12_231 n h
  · exact OMA.C1135.d12_383 n h
  · exact OMA.C1135.d12_463 n h
  · exact OMA.C1135.d12_615 n h
  · exact OMA.C1135.d12_879 n h
  · exact OMA.C1135.d12_935 n h
  · exact OMA.C1135.d12_1019 n h
  · exact OMA.C1135.d12_1087 n h
  · exact OMA.C1135.d12_1231 n h
  · exact OMA.C1135.d12_1435 n h
  · exact OMA.C1135.d12_1647 n h
  · exact OMA.C1135.d12_1703 n h
  · exact OMA.C1135.d12_1787 n h
  · exact OMA.C1135.d12_1823 n h
  · exact OMA.C1135.d12_1855 n h
  · exact OMA.C1135.d12_2031 n h
  · exact OMA.C1135.d12_2203 n h
  · exact OMA.C1135.d12_2239 n h
  · exact OMA.C1135.d12_2351 n h
  · exact OMA.C1135.d12_2587 n h
  · exact OMA.C1135.d12_2591 n h
  · exact OMA.C1135.d12_2907 n h
  · exact OMA.C1135.d12_2975 n h
  · exact OMA.C1135.d12_3119 n h
  · exact OMA.C1135.d12_3143 n h
  · exact OMA.C1135.d12_3295 n h
  · exact OMA.C1135.d12_3559 n h
  · exact OMA.C1135.d12_3675 n h
  · exact OMA.C1135.d12_3911 n h
  · exact OMA.C1135.d12_4063 n h
