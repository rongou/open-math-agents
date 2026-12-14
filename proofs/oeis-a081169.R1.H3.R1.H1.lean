import OMAReductions.R_oeis_a081169_R1_H3_R1

-- Step oeis-a081169.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a081169.R1.H3.R1
-- Credit: @MatEE404
-- Each class y = 8192 t + r is followed symbolically: every iterate is affine in t with an even
-- coefficient until the value drops below y, so the parity at each step is fixed by r.

namespace OMA.Q1A081169

open OMA.S_oeis_a081169

lemma sd (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 0 ∧ A = 2 * a ∧ B = 2 * b) :
    tmap (A * t + B) = a * t + b := by
  obtain ⟨_, _, rfl, rfl⟩ := h
  rw [show 2 * a * t + 2 * b = 2 * (a * t + b) by ring]
  generalize a * t + b = x
  unfold tmap
  rw [if_pos (by omega)]
  omega

lemma sm (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 1 ∧ a = 3 * A ∧ b = 3 * B - 1) :
    tmap (A * t + B) = a * t + b := by
  obtain ⟨hA, hB, rfl, rfl⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, A = 2 * q := ⟨A / 2, by omega⟩
  rw [show 3 * (2 * q) * t = 6 * (q * t) by ring, show 2 * q * t = 2 * (q * t) by ring]
  generalize q * t = x
  unfold tmap
  rw [if_neg (by omega)]
  omega

lemma d145 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 145) < 8192 * t + 145 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 145 24576 434 t (by decide),
    Function.iterate_succ_apply, sd 24576 434 12288 217 t (by decide),
    Function.iterate_succ_apply, sm 12288 217 36864 650 t (by decide),
    Function.iterate_succ_apply, sd 36864 650 18432 325 t (by decide),
    Function.iterate_succ_apply, sm 18432 325 55296 974 t (by decide),
    Function.iterate_succ_apply, sd 55296 974 27648 487 t (by decide),
    Function.iterate_succ_apply, sm 27648 487 82944 1460 t (by decide),
    Function.iterate_succ_apply, sd 82944 1460 41472 730 t (by decide),
    Function.iterate_succ_apply, sd 41472 730 20736 365 t (by decide),
    Function.iterate_succ_apply, sm 20736 365 62208 1094 t (by decide),
    Function.iterate_succ_apply, sd 62208 1094 31104 547 t (by decide),
    Function.iterate_succ_apply, sm 31104 547 93312 1640 t (by decide),
    Function.iterate_succ_apply, sd 93312 1640 46656 820 t (by decide),
    Function.iterate_succ_apply, sd 46656 820 23328 410 t (by decide),
    Function.iterate_succ_apply, sd 23328 410 11664 205 t (by decide),
    Function.iterate_succ_apply, sm 11664 205 34992 614 t (by decide),
    Function.iterate_succ_apply, sd 34992 614 17496 307 t (by decide),
    Function.iterate_succ_apply, sm 17496 307 52488 920 t (by decide),
    Function.iterate_succ_apply, sd 52488 920 26244 460 t (by decide),
    Function.iterate_succ_apply, sd 26244 460 13122 230 t (by decide),
    Function.iterate_succ_apply, sd 13122 230 6561 115 t (by decide), Function.iterate_zero_apply]
  omega

lemma d185 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 185) < 8192 * t + 185 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 185 24576 554 t (by decide),
    Function.iterate_succ_apply, sd 24576 554 12288 277 t (by decide),
    Function.iterate_succ_apply, sm 12288 277 36864 830 t (by decide),
    Function.iterate_succ_apply, sd 36864 830 18432 415 t (by decide),
    Function.iterate_succ_apply, sm 18432 415 55296 1244 t (by decide),
    Function.iterate_succ_apply, sd 55296 1244 27648 622 t (by decide),
    Function.iterate_succ_apply, sd 27648 622 13824 311 t (by decide),
    Function.iterate_succ_apply, sm 13824 311 41472 932 t (by decide),
    Function.iterate_succ_apply, sd 41472 932 20736 466 t (by decide),
    Function.iterate_succ_apply, sd 20736 466 10368 233 t (by decide),
    Function.iterate_succ_apply, sm 10368 233 31104 698 t (by decide),
    Function.iterate_succ_apply, sd 31104 698 15552 349 t (by decide),
    Function.iterate_succ_apply, sm 15552 349 46656 1046 t (by decide),
    Function.iterate_succ_apply, sd 46656 1046 23328 523 t (by decide),
    Function.iterate_succ_apply, sm 23328 523 69984 1568 t (by decide),
    Function.iterate_succ_apply, sd 69984 1568 34992 784 t (by decide),
    Function.iterate_succ_apply, sd 34992 784 17496 392 t (by decide),
    Function.iterate_succ_apply, sd 17496 392 8748 196 t (by decide),
    Function.iterate_succ_apply, sd 8748 196 4374 98 t (by decide), Function.iterate_zero_apply]
  omega

lemma d401 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 401) < 8192 * t + 401 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 401 24576 1202 t (by decide),
    Function.iterate_succ_apply, sd 24576 1202 12288 601 t (by decide),
    Function.iterate_succ_apply, sm 12288 601 36864 1802 t (by decide),
    Function.iterate_succ_apply, sd 36864 1802 18432 901 t (by decide),
    Function.iterate_succ_apply, sm 18432 901 55296 2702 t (by decide),
    Function.iterate_succ_apply, sd 55296 2702 27648 1351 t (by decide),
    Function.iterate_succ_apply, sm 27648 1351 82944 4052 t (by decide),
    Function.iterate_succ_apply, sd 82944 4052 41472 2026 t (by decide),
    Function.iterate_succ_apply, sd 41472 2026 20736 1013 t (by decide),
    Function.iterate_succ_apply, sm 20736 1013 62208 3038 t (by decide),
    Function.iterate_succ_apply, sd 62208 3038 31104 1519 t (by decide),
    Function.iterate_succ_apply, sm 31104 1519 93312 4556 t (by decide),
    Function.iterate_succ_apply, sd 93312 4556 46656 2278 t (by decide),
    Function.iterate_succ_apply, sd 46656 2278 23328 1139 t (by decide),
    Function.iterate_succ_apply, sm 23328 1139 69984 3416 t (by decide),
    Function.iterate_succ_apply, sd 69984 3416 34992 1708 t (by decide),
    Function.iterate_succ_apply, sd 34992 1708 17496 854 t (by decide),
    Function.iterate_succ_apply, sd 17496 854 8748 427 t (by decide),
    Function.iterate_succ_apply, sm 8748 427 26244 1280 t (by decide),
    Function.iterate_succ_apply, sd 26244 1280 13122 640 t (by decide),
    Function.iterate_succ_apply, sd 13122 640 6561 320 t (by decide), Function.iterate_zero_apply]
  omega

lemma d421 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 421) < 8192 * t + 421 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 421 24576 1262 t (by decide),
    Function.iterate_succ_apply, sd 24576 1262 12288 631 t (by decide),
    Function.iterate_succ_apply, sm 12288 631 36864 1892 t (by decide),
    Function.iterate_succ_apply, sd 36864 1892 18432 946 t (by decide),
    Function.iterate_succ_apply, sd 18432 946 9216 473 t (by decide),
    Function.iterate_succ_apply, sm 9216 473 27648 1418 t (by decide),
    Function.iterate_succ_apply, sd 27648 1418 13824 709 t (by decide),
    Function.iterate_succ_apply, sm 13824 709 41472 2126 t (by decide),
    Function.iterate_succ_apply, sd 41472 2126 20736 1063 t (by decide),
    Function.iterate_succ_apply, sm 20736 1063 62208 3188 t (by decide),
    Function.iterate_succ_apply, sd 62208 3188 31104 1594 t (by decide),
    Function.iterate_succ_apply, sd 31104 1594 15552 797 t (by decide),
    Function.iterate_succ_apply, sm 15552 797 46656 2390 t (by decide),
    Function.iterate_succ_apply, sd 46656 2390 23328 1195 t (by decide),
    Function.iterate_succ_apply, sm 23328 1195 69984 3584 t (by decide),
    Function.iterate_succ_apply, sd 69984 3584 34992 1792 t (by decide),
    Function.iterate_succ_apply, sd 34992 1792 17496 896 t (by decide),
    Function.iterate_succ_apply, sd 17496 896 8748 448 t (by decide),
    Function.iterate_succ_apply, sd 8748 448 4374 224 t (by decide), Function.iterate_zero_apply]
  omega

lemma d441 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 441) < 8192 * t + 441 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 441 24576 1322 t (by decide),
    Function.iterate_succ_apply, sd 24576 1322 12288 661 t (by decide),
    Function.iterate_succ_apply, sm 12288 661 36864 1982 t (by decide),
    Function.iterate_succ_apply, sd 36864 1982 18432 991 t (by decide),
    Function.iterate_succ_apply, sm 18432 991 55296 2972 t (by decide),
    Function.iterate_succ_apply, sd 55296 2972 27648 1486 t (by decide),
    Function.iterate_succ_apply, sd 27648 1486 13824 743 t (by decide),
    Function.iterate_succ_apply, sm 13824 743 41472 2228 t (by decide),
    Function.iterate_succ_apply, sd 41472 2228 20736 1114 t (by decide),
    Function.iterate_succ_apply, sd 20736 1114 10368 557 t (by decide),
    Function.iterate_succ_apply, sm 10368 557 31104 1670 t (by decide),
    Function.iterate_succ_apply, sd 31104 1670 15552 835 t (by decide),
    Function.iterate_succ_apply, sm 15552 835 46656 2504 t (by decide),
    Function.iterate_succ_apply, sd 46656 2504 23328 1252 t (by decide),
    Function.iterate_succ_apply, sd 23328 1252 11664 626 t (by decide),
    Function.iterate_succ_apply, sd 11664 626 5832 313 t (by decide), Function.iterate_zero_apply]
  omega

lemma d657 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 657) < 8192 * t + 657 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 657 24576 1970 t (by decide),
    Function.iterate_succ_apply, sd 24576 1970 12288 985 t (by decide),
    Function.iterate_succ_apply, sm 12288 985 36864 2954 t (by decide),
    Function.iterate_succ_apply, sd 36864 2954 18432 1477 t (by decide),
    Function.iterate_succ_apply, sm 18432 1477 55296 4430 t (by decide),
    Function.iterate_succ_apply, sd 55296 4430 27648 2215 t (by decide),
    Function.iterate_succ_apply, sm 27648 2215 82944 6644 t (by decide),
    Function.iterate_succ_apply, sd 82944 6644 41472 3322 t (by decide),
    Function.iterate_succ_apply, sd 41472 3322 20736 1661 t (by decide),
    Function.iterate_succ_apply, sm 20736 1661 62208 4982 t (by decide),
    Function.iterate_succ_apply, sd 62208 4982 31104 2491 t (by decide),
    Function.iterate_succ_apply, sm 31104 2491 93312 7472 t (by decide),
    Function.iterate_succ_apply, sd 93312 7472 46656 3736 t (by decide),
    Function.iterate_succ_apply, sd 46656 3736 23328 1868 t (by decide),
    Function.iterate_succ_apply, sd 23328 1868 11664 934 t (by decide),
    Function.iterate_succ_apply, sd 11664 934 5832 467 t (by decide), Function.iterate_zero_apply]
  omega

lemma d677 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 677) < 8192 * t + 677 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 677 24576 2030 t (by decide),
    Function.iterate_succ_apply, sd 24576 2030 12288 1015 t (by decide),
    Function.iterate_succ_apply, sm 12288 1015 36864 3044 t (by decide),
    Function.iterate_succ_apply, sd 36864 3044 18432 1522 t (by decide),
    Function.iterate_succ_apply, sd 18432 1522 9216 761 t (by decide),
    Function.iterate_succ_apply, sm 9216 761 27648 2282 t (by decide),
    Function.iterate_succ_apply, sd 27648 2282 13824 1141 t (by decide),
    Function.iterate_succ_apply, sm 13824 1141 41472 3422 t (by decide),
    Function.iterate_succ_apply, sd 41472 3422 20736 1711 t (by decide),
    Function.iterate_succ_apply, sm 20736 1711 62208 5132 t (by decide),
    Function.iterate_succ_apply, sd 62208 5132 31104 2566 t (by decide),
    Function.iterate_succ_apply, sd 31104 2566 15552 1283 t (by decide),
    Function.iterate_succ_apply, sm 15552 1283 46656 3848 t (by decide),
    Function.iterate_succ_apply, sd 46656 3848 23328 1924 t (by decide),
    Function.iterate_succ_apply, sd 23328 1924 11664 962 t (by decide),
    Function.iterate_succ_apply, sd 11664 962 5832 481 t (by decide), Function.iterate_zero_apply]
  omega

lemma d697 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 697) < 8192 * t + 697 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 697 24576 2090 t (by decide),
    Function.iterate_succ_apply, sd 24576 2090 12288 1045 t (by decide),
    Function.iterate_succ_apply, sm 12288 1045 36864 3134 t (by decide),
    Function.iterate_succ_apply, sd 36864 3134 18432 1567 t (by decide),
    Function.iterate_succ_apply, sm 18432 1567 55296 4700 t (by decide),
    Function.iterate_succ_apply, sd 55296 4700 27648 2350 t (by decide),
    Function.iterate_succ_apply, sd 27648 2350 13824 1175 t (by decide),
    Function.iterate_succ_apply, sm 13824 1175 41472 3524 t (by decide),
    Function.iterate_succ_apply, sd 41472 3524 20736 1762 t (by decide),
    Function.iterate_succ_apply, sd 20736 1762 10368 881 t (by decide),
    Function.iterate_succ_apply, sm 10368 881 31104 2642 t (by decide),
    Function.iterate_succ_apply, sd 31104 2642 15552 1321 t (by decide),
    Function.iterate_succ_apply, sm 15552 1321 46656 3962 t (by decide),
    Function.iterate_succ_apply, sd 46656 3962 23328 1981 t (by decide),
    Function.iterate_succ_apply, sm 23328 1981 69984 5942 t (by decide),
    Function.iterate_succ_apply, sd 69984 5942 34992 2971 t (by decide),
    Function.iterate_succ_apply, sm 34992 2971 104976 8912 t (by decide),
    Function.iterate_succ_apply, sd 104976 8912 52488 4456 t (by decide),
    Function.iterate_succ_apply, sd 52488 4456 26244 2228 t (by decide),
    Function.iterate_succ_apply, sd 26244 2228 13122 1114 t (by decide),
    Function.iterate_succ_apply, sd 13122 1114 6561 557 t (by decide), Function.iterate_zero_apply]
  omega

lemma d933 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 933) < 8192 * t + 933 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 933 24576 2798 t (by decide),
    Function.iterate_succ_apply, sd 24576 2798 12288 1399 t (by decide),
    Function.iterate_succ_apply, sm 12288 1399 36864 4196 t (by decide),
    Function.iterate_succ_apply, sd 36864 4196 18432 2098 t (by decide),
    Function.iterate_succ_apply, sd 18432 2098 9216 1049 t (by decide),
    Function.iterate_succ_apply, sm 9216 1049 27648 3146 t (by decide),
    Function.iterate_succ_apply, sd 27648 3146 13824 1573 t (by decide),
    Function.iterate_succ_apply, sm 13824 1573 41472 4718 t (by decide),
    Function.iterate_succ_apply, sd 41472 4718 20736 2359 t (by decide),
    Function.iterate_succ_apply, sm 20736 2359 62208 7076 t (by decide),
    Function.iterate_succ_apply, sd 62208 7076 31104 3538 t (by decide),
    Function.iterate_succ_apply, sd 31104 3538 15552 1769 t (by decide),
    Function.iterate_succ_apply, sm 15552 1769 46656 5306 t (by decide),
    Function.iterate_succ_apply, sd 46656 5306 23328 2653 t (by decide),
    Function.iterate_succ_apply, sm 23328 2653 69984 7958 t (by decide),
    Function.iterate_succ_apply, sd 69984 7958 34992 3979 t (by decide),
    Function.iterate_succ_apply, sm 34992 3979 104976 11936 t (by decide),
    Function.iterate_succ_apply, sd 104976 11936 52488 5968 t (by decide),
    Function.iterate_succ_apply, sd 52488 5968 26244 2984 t (by decide),
    Function.iterate_succ_apply, sd 26244 2984 13122 1492 t (by decide),
    Function.iterate_succ_apply, sd 13122 1492 6561 746 t (by decide), Function.iterate_zero_apply]
  omega

lemma d953 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 953) < 8192 * t + 953 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 953 24576 2858 t (by decide),
    Function.iterate_succ_apply, sd 24576 2858 12288 1429 t (by decide),
    Function.iterate_succ_apply, sm 12288 1429 36864 4286 t (by decide),
    Function.iterate_succ_apply, sd 36864 4286 18432 2143 t (by decide),
    Function.iterate_succ_apply, sm 18432 2143 55296 6428 t (by decide),
    Function.iterate_succ_apply, sd 55296 6428 27648 3214 t (by decide),
    Function.iterate_succ_apply, sd 27648 3214 13824 1607 t (by decide),
    Function.iterate_succ_apply, sm 13824 1607 41472 4820 t (by decide),
    Function.iterate_succ_apply, sd 41472 4820 20736 2410 t (by decide),
    Function.iterate_succ_apply, sd 20736 2410 10368 1205 t (by decide),
    Function.iterate_succ_apply, sm 10368 1205 31104 3614 t (by decide),
    Function.iterate_succ_apply, sd 31104 3614 15552 1807 t (by decide),
    Function.iterate_succ_apply, sm 15552 1807 46656 5420 t (by decide),
    Function.iterate_succ_apply, sd 46656 5420 23328 2710 t (by decide),
    Function.iterate_succ_apply, sd 23328 2710 11664 1355 t (by decide),
    Function.iterate_succ_apply, sm 11664 1355 34992 4064 t (by decide),
    Function.iterate_succ_apply, sd 34992 4064 17496 2032 t (by decide),
    Function.iterate_succ_apply, sd 17496 2032 8748 1016 t (by decide),
    Function.iterate_succ_apply, sd 8748 1016 4374 508 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1169 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1169) < 8192 * t + 1169 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1169 24576 3506 t (by decide),
    Function.iterate_succ_apply, sd 24576 3506 12288 1753 t (by decide),
    Function.iterate_succ_apply, sm 12288 1753 36864 5258 t (by decide),
    Function.iterate_succ_apply, sd 36864 5258 18432 2629 t (by decide),
    Function.iterate_succ_apply, sm 18432 2629 55296 7886 t (by decide),
    Function.iterate_succ_apply, sd 55296 7886 27648 3943 t (by decide),
    Function.iterate_succ_apply, sm 27648 3943 82944 11828 t (by decide),
    Function.iterate_succ_apply, sd 82944 11828 41472 5914 t (by decide),
    Function.iterate_succ_apply, sd 41472 5914 20736 2957 t (by decide),
    Function.iterate_succ_apply, sm 20736 2957 62208 8870 t (by decide),
    Function.iterate_succ_apply, sd 62208 8870 31104 4435 t (by decide),
    Function.iterate_succ_apply, sm 31104 4435 93312 13304 t (by decide),
    Function.iterate_succ_apply, sd 93312 13304 46656 6652 t (by decide),
    Function.iterate_succ_apply, sd 46656 6652 23328 3326 t (by decide),
    Function.iterate_succ_apply, sd 23328 3326 11664 1663 t (by decide),
    Function.iterate_succ_apply, sm 11664 1663 34992 4988 t (by decide),
    Function.iterate_succ_apply, sd 34992 4988 17496 2494 t (by decide),
    Function.iterate_succ_apply, sd 17496 2494 8748 1247 t (by decide),
    Function.iterate_succ_apply, sm 8748 1247 26244 3740 t (by decide),
    Function.iterate_succ_apply, sd 26244 3740 13122 1870 t (by decide),
    Function.iterate_succ_apply, sd 13122 1870 6561 935 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1189 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1189) < 8192 * t + 1189 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1189 24576 3566 t (by decide),
    Function.iterate_succ_apply, sd 24576 3566 12288 1783 t (by decide),
    Function.iterate_succ_apply, sm 12288 1783 36864 5348 t (by decide),
    Function.iterate_succ_apply, sd 36864 5348 18432 2674 t (by decide),
    Function.iterate_succ_apply, sd 18432 2674 9216 1337 t (by decide),
    Function.iterate_succ_apply, sm 9216 1337 27648 4010 t (by decide),
    Function.iterate_succ_apply, sd 27648 4010 13824 2005 t (by decide),
    Function.iterate_succ_apply, sm 13824 2005 41472 6014 t (by decide),
    Function.iterate_succ_apply, sd 41472 6014 20736 3007 t (by decide),
    Function.iterate_succ_apply, sm 20736 3007 62208 9020 t (by decide),
    Function.iterate_succ_apply, sd 62208 9020 31104 4510 t (by decide),
    Function.iterate_succ_apply, sd 31104 4510 15552 2255 t (by decide),
    Function.iterate_succ_apply, sm 15552 2255 46656 6764 t (by decide),
    Function.iterate_succ_apply, sd 46656 6764 23328 3382 t (by decide),
    Function.iterate_succ_apply, sd 23328 3382 11664 1691 t (by decide),
    Function.iterate_succ_apply, sm 11664 1691 34992 5072 t (by decide),
    Function.iterate_succ_apply, sd 34992 5072 17496 2536 t (by decide),
    Function.iterate_succ_apply, sd 17496 2536 8748 1268 t (by decide),
    Function.iterate_succ_apply, sd 8748 1268 4374 634 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1209 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1209) < 8192 * t + 1209 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1209 24576 3626 t (by decide),
    Function.iterate_succ_apply, sd 24576 3626 12288 1813 t (by decide),
    Function.iterate_succ_apply, sm 12288 1813 36864 5438 t (by decide),
    Function.iterate_succ_apply, sd 36864 5438 18432 2719 t (by decide),
    Function.iterate_succ_apply, sm 18432 2719 55296 8156 t (by decide),
    Function.iterate_succ_apply, sd 55296 8156 27648 4078 t (by decide),
    Function.iterate_succ_apply, sd 27648 4078 13824 2039 t (by decide),
    Function.iterate_succ_apply, sm 13824 2039 41472 6116 t (by decide),
    Function.iterate_succ_apply, sd 41472 6116 20736 3058 t (by decide),
    Function.iterate_succ_apply, sd 20736 3058 10368 1529 t (by decide),
    Function.iterate_succ_apply, sm 10368 1529 31104 4586 t (by decide),
    Function.iterate_succ_apply, sd 31104 4586 15552 2293 t (by decide),
    Function.iterate_succ_apply, sm 15552 2293 46656 6878 t (by decide),
    Function.iterate_succ_apply, sd 46656 6878 23328 3439 t (by decide),
    Function.iterate_succ_apply, sm 23328 3439 69984 10316 t (by decide),
    Function.iterate_succ_apply, sd 69984 10316 34992 5158 t (by decide),
    Function.iterate_succ_apply, sd 34992 5158 17496 2579 t (by decide),
    Function.iterate_succ_apply, sm 17496 2579 52488 7736 t (by decide),
    Function.iterate_succ_apply, sd 52488 7736 26244 3868 t (by decide),
    Function.iterate_succ_apply, sd 26244 3868 13122 1934 t (by decide),
    Function.iterate_succ_apply, sd 13122 1934 6561 967 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1445 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1445) < 8192 * t + 1445 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1445 24576 4334 t (by decide),
    Function.iterate_succ_apply, sd 24576 4334 12288 2167 t (by decide),
    Function.iterate_succ_apply, sm 12288 2167 36864 6500 t (by decide),
    Function.iterate_succ_apply, sd 36864 6500 18432 3250 t (by decide),
    Function.iterate_succ_apply, sd 18432 3250 9216 1625 t (by decide),
    Function.iterate_succ_apply, sm 9216 1625 27648 4874 t (by decide),
    Function.iterate_succ_apply, sd 27648 4874 13824 2437 t (by decide),
    Function.iterate_succ_apply, sm 13824 2437 41472 7310 t (by decide),
    Function.iterate_succ_apply, sd 41472 7310 20736 3655 t (by decide),
    Function.iterate_succ_apply, sm 20736 3655 62208 10964 t (by decide),
    Function.iterate_succ_apply, sd 62208 10964 31104 5482 t (by decide),
    Function.iterate_succ_apply, sd 31104 5482 15552 2741 t (by decide),
    Function.iterate_succ_apply, sm 15552 2741 46656 8222 t (by decide),
    Function.iterate_succ_apply, sd 46656 8222 23328 4111 t (by decide),
    Function.iterate_succ_apply, sm 23328 4111 69984 12332 t (by decide),
    Function.iterate_succ_apply, sd 69984 12332 34992 6166 t (by decide),
    Function.iterate_succ_apply, sd 34992 6166 17496 3083 t (by decide),
    Function.iterate_succ_apply, sm 17496 3083 52488 9248 t (by decide),
    Function.iterate_succ_apply, sd 52488 9248 26244 4624 t (by decide),
    Function.iterate_succ_apply, sd 26244 4624 13122 2312 t (by decide),
    Function.iterate_succ_apply, sd 13122 2312 6561 1156 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1465 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1465) < 8192 * t + 1465 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1465 24576 4394 t (by decide),
    Function.iterate_succ_apply, sd 24576 4394 12288 2197 t (by decide),
    Function.iterate_succ_apply, sm 12288 2197 36864 6590 t (by decide),
    Function.iterate_succ_apply, sd 36864 6590 18432 3295 t (by decide),
    Function.iterate_succ_apply, sm 18432 3295 55296 9884 t (by decide),
    Function.iterate_succ_apply, sd 55296 9884 27648 4942 t (by decide),
    Function.iterate_succ_apply, sd 27648 4942 13824 2471 t (by decide),
    Function.iterate_succ_apply, sm 13824 2471 41472 7412 t (by decide),
    Function.iterate_succ_apply, sd 41472 7412 20736 3706 t (by decide),
    Function.iterate_succ_apply, sd 20736 3706 10368 1853 t (by decide),
    Function.iterate_succ_apply, sm 10368 1853 31104 5558 t (by decide),
    Function.iterate_succ_apply, sd 31104 5558 15552 2779 t (by decide),
    Function.iterate_succ_apply, sm 15552 2779 46656 8336 t (by decide),
    Function.iterate_succ_apply, sd 46656 8336 23328 4168 t (by decide),
    Function.iterate_succ_apply, sd 23328 4168 11664 2084 t (by decide),
    Function.iterate_succ_apply, sd 11664 2084 5832 1042 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1681 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1681) < 8192 * t + 1681 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1681 24576 5042 t (by decide),
    Function.iterate_succ_apply, sd 24576 5042 12288 2521 t (by decide),
    Function.iterate_succ_apply, sm 12288 2521 36864 7562 t (by decide),
    Function.iterate_succ_apply, sd 36864 7562 18432 3781 t (by decide),
    Function.iterate_succ_apply, sm 18432 3781 55296 11342 t (by decide),
    Function.iterate_succ_apply, sd 55296 11342 27648 5671 t (by decide),
    Function.iterate_succ_apply, sm 27648 5671 82944 17012 t (by decide),
    Function.iterate_succ_apply, sd 82944 17012 41472 8506 t (by decide),
    Function.iterate_succ_apply, sd 41472 8506 20736 4253 t (by decide),
    Function.iterate_succ_apply, sm 20736 4253 62208 12758 t (by decide),
    Function.iterate_succ_apply, sd 62208 12758 31104 6379 t (by decide),
    Function.iterate_succ_apply, sm 31104 6379 93312 19136 t (by decide),
    Function.iterate_succ_apply, sd 93312 19136 46656 9568 t (by decide),
    Function.iterate_succ_apply, sd 46656 9568 23328 4784 t (by decide),
    Function.iterate_succ_apply, sd 23328 4784 11664 2392 t (by decide),
    Function.iterate_succ_apply, sd 11664 2392 5832 1196 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1701 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1701) < 8192 * t + 1701 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1701 24576 5102 t (by decide),
    Function.iterate_succ_apply, sd 24576 5102 12288 2551 t (by decide),
    Function.iterate_succ_apply, sm 12288 2551 36864 7652 t (by decide),
    Function.iterate_succ_apply, sd 36864 7652 18432 3826 t (by decide),
    Function.iterate_succ_apply, sd 18432 3826 9216 1913 t (by decide),
    Function.iterate_succ_apply, sm 9216 1913 27648 5738 t (by decide),
    Function.iterate_succ_apply, sd 27648 5738 13824 2869 t (by decide),
    Function.iterate_succ_apply, sm 13824 2869 41472 8606 t (by decide),
    Function.iterate_succ_apply, sd 41472 8606 20736 4303 t (by decide),
    Function.iterate_succ_apply, sm 20736 4303 62208 12908 t (by decide),
    Function.iterate_succ_apply, sd 62208 12908 31104 6454 t (by decide),
    Function.iterate_succ_apply, sd 31104 6454 15552 3227 t (by decide),
    Function.iterate_succ_apply, sm 15552 3227 46656 9680 t (by decide),
    Function.iterate_succ_apply, sd 46656 9680 23328 4840 t (by decide),
    Function.iterate_succ_apply, sd 23328 4840 11664 2420 t (by decide),
    Function.iterate_succ_apply, sd 11664 2420 5832 1210 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1977 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1977) < 8192 * t + 1977 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1977 24576 5930 t (by decide),
    Function.iterate_succ_apply, sd 24576 5930 12288 2965 t (by decide),
    Function.iterate_succ_apply, sm 12288 2965 36864 8894 t (by decide),
    Function.iterate_succ_apply, sd 36864 8894 18432 4447 t (by decide),
    Function.iterate_succ_apply, sm 18432 4447 55296 13340 t (by decide),
    Function.iterate_succ_apply, sd 55296 13340 27648 6670 t (by decide),
    Function.iterate_succ_apply, sd 27648 6670 13824 3335 t (by decide),
    Function.iterate_succ_apply, sm 13824 3335 41472 10004 t (by decide),
    Function.iterate_succ_apply, sd 41472 10004 20736 5002 t (by decide),
    Function.iterate_succ_apply, sd 20736 5002 10368 2501 t (by decide),
    Function.iterate_succ_apply, sm 10368 2501 31104 7502 t (by decide),
    Function.iterate_succ_apply, sd 31104 7502 15552 3751 t (by decide),
    Function.iterate_succ_apply, sm 15552 3751 46656 11252 t (by decide),
    Function.iterate_succ_apply, sd 46656 11252 23328 5626 t (by decide),
    Function.iterate_succ_apply, sd 23328 5626 11664 2813 t (by decide),
    Function.iterate_succ_apply, sm 11664 2813 34992 8438 t (by decide),
    Function.iterate_succ_apply, sd 34992 8438 17496 4219 t (by decide),
    Function.iterate_succ_apply, sm 17496 4219 52488 12656 t (by decide),
    Function.iterate_succ_apply, sd 52488 12656 26244 6328 t (by decide),
    Function.iterate_succ_apply, sd 26244 6328 13122 3164 t (by decide),
    Function.iterate_succ_apply, sd 13122 3164 6561 1582 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2213 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2213) < 8192 * t + 2213 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2213 24576 6638 t (by decide),
    Function.iterate_succ_apply, sd 24576 6638 12288 3319 t (by decide),
    Function.iterate_succ_apply, sm 12288 3319 36864 9956 t (by decide),
    Function.iterate_succ_apply, sd 36864 9956 18432 4978 t (by decide),
    Function.iterate_succ_apply, sd 18432 4978 9216 2489 t (by decide),
    Function.iterate_succ_apply, sm 9216 2489 27648 7466 t (by decide),
    Function.iterate_succ_apply, sd 27648 7466 13824 3733 t (by decide),
    Function.iterate_succ_apply, sm 13824 3733 41472 11198 t (by decide),
    Function.iterate_succ_apply, sd 41472 11198 20736 5599 t (by decide),
    Function.iterate_succ_apply, sm 20736 5599 62208 16796 t (by decide),
    Function.iterate_succ_apply, sd 62208 16796 31104 8398 t (by decide),
    Function.iterate_succ_apply, sd 31104 8398 15552 4199 t (by decide),
    Function.iterate_succ_apply, sm 15552 4199 46656 12596 t (by decide),
    Function.iterate_succ_apply, sd 46656 12596 23328 6298 t (by decide),
    Function.iterate_succ_apply, sd 23328 6298 11664 3149 t (by decide),
    Function.iterate_succ_apply, sm 11664 3149 34992 9446 t (by decide),
    Function.iterate_succ_apply, sd 34992 9446 17496 4723 t (by decide),
    Function.iterate_succ_apply, sm 17496 4723 52488 14168 t (by decide),
    Function.iterate_succ_apply, sd 52488 14168 26244 7084 t (by decide),
    Function.iterate_succ_apply, sd 26244 7084 13122 3542 t (by decide),
    Function.iterate_succ_apply, sd 13122 3542 6561 1771 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2233 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2233) < 8192 * t + 2233 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2233 24576 6698 t (by decide),
    Function.iterate_succ_apply, sd 24576 6698 12288 3349 t (by decide),
    Function.iterate_succ_apply, sm 12288 3349 36864 10046 t (by decide),
    Function.iterate_succ_apply, sd 36864 10046 18432 5023 t (by decide),
    Function.iterate_succ_apply, sm 18432 5023 55296 15068 t (by decide),
    Function.iterate_succ_apply, sd 55296 15068 27648 7534 t (by decide),
    Function.iterate_succ_apply, sd 27648 7534 13824 3767 t (by decide),
    Function.iterate_succ_apply, sm 13824 3767 41472 11300 t (by decide),
    Function.iterate_succ_apply, sd 41472 11300 20736 5650 t (by decide),
    Function.iterate_succ_apply, sd 20736 5650 10368 2825 t (by decide),
    Function.iterate_succ_apply, sm 10368 2825 31104 8474 t (by decide),
    Function.iterate_succ_apply, sd 31104 8474 15552 4237 t (by decide),
    Function.iterate_succ_apply, sm 15552 4237 46656 12710 t (by decide),
    Function.iterate_succ_apply, sd 46656 12710 23328 6355 t (by decide),
    Function.iterate_succ_apply, sm 23328 6355 69984 19064 t (by decide),
    Function.iterate_succ_apply, sd 69984 19064 34992 9532 t (by decide),
    Function.iterate_succ_apply, sd 34992 9532 17496 4766 t (by decide),
    Function.iterate_succ_apply, sd 17496 4766 8748 2383 t (by decide),
    Function.iterate_succ_apply, sm 8748 2383 26244 7148 t (by decide),
    Function.iterate_succ_apply, sd 26244 7148 13122 3574 t (by decide),
    Function.iterate_succ_apply, sd 13122 3574 6561 1787 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2449 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2449) < 8192 * t + 2449 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2449 24576 7346 t (by decide),
    Function.iterate_succ_apply, sd 24576 7346 12288 3673 t (by decide),
    Function.iterate_succ_apply, sm 12288 3673 36864 11018 t (by decide),
    Function.iterate_succ_apply, sd 36864 11018 18432 5509 t (by decide),
    Function.iterate_succ_apply, sm 18432 5509 55296 16526 t (by decide),
    Function.iterate_succ_apply, sd 55296 16526 27648 8263 t (by decide),
    Function.iterate_succ_apply, sm 27648 8263 82944 24788 t (by decide),
    Function.iterate_succ_apply, sd 82944 24788 41472 12394 t (by decide),
    Function.iterate_succ_apply, sd 41472 12394 20736 6197 t (by decide),
    Function.iterate_succ_apply, sm 20736 6197 62208 18590 t (by decide),
    Function.iterate_succ_apply, sd 62208 18590 31104 9295 t (by decide),
    Function.iterate_succ_apply, sm 31104 9295 93312 27884 t (by decide),
    Function.iterate_succ_apply, sd 93312 27884 46656 13942 t (by decide),
    Function.iterate_succ_apply, sd 46656 13942 23328 6971 t (by decide),
    Function.iterate_succ_apply, sm 23328 6971 69984 20912 t (by decide),
    Function.iterate_succ_apply, sd 69984 20912 34992 10456 t (by decide),
    Function.iterate_succ_apply, sd 34992 10456 17496 5228 t (by decide),
    Function.iterate_succ_apply, sd 17496 5228 8748 2614 t (by decide),
    Function.iterate_succ_apply, sd 8748 2614 4374 1307 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2469 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2469) < 8192 * t + 2469 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2469 24576 7406 t (by decide),
    Function.iterate_succ_apply, sd 24576 7406 12288 3703 t (by decide),
    Function.iterate_succ_apply, sm 12288 3703 36864 11108 t (by decide),
    Function.iterate_succ_apply, sd 36864 11108 18432 5554 t (by decide),
    Function.iterate_succ_apply, sd 18432 5554 9216 2777 t (by decide),
    Function.iterate_succ_apply, sm 9216 2777 27648 8330 t (by decide),
    Function.iterate_succ_apply, sd 27648 8330 13824 4165 t (by decide),
    Function.iterate_succ_apply, sm 13824 4165 41472 12494 t (by decide),
    Function.iterate_succ_apply, sd 41472 12494 20736 6247 t (by decide),
    Function.iterate_succ_apply, sm 20736 6247 62208 18740 t (by decide),
    Function.iterate_succ_apply, sd 62208 18740 31104 9370 t (by decide),
    Function.iterate_succ_apply, sd 31104 9370 15552 4685 t (by decide),
    Function.iterate_succ_apply, sm 15552 4685 46656 14054 t (by decide),
    Function.iterate_succ_apply, sd 46656 14054 23328 7027 t (by decide),
    Function.iterate_succ_apply, sm 23328 7027 69984 21080 t (by decide),
    Function.iterate_succ_apply, sd 69984 21080 34992 10540 t (by decide),
    Function.iterate_succ_apply, sd 34992 10540 17496 5270 t (by decide),
    Function.iterate_succ_apply, sd 17496 5270 8748 2635 t (by decide),
    Function.iterate_succ_apply, sm 8748 2635 26244 7904 t (by decide),
    Function.iterate_succ_apply, sd 26244 7904 13122 3952 t (by decide),
    Function.iterate_succ_apply, sd 13122 3952 6561 1976 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2489 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2489) < 8192 * t + 2489 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2489 24576 7466 t (by decide),
    Function.iterate_succ_apply, sd 24576 7466 12288 3733 t (by decide),
    Function.iterate_succ_apply, sm 12288 3733 36864 11198 t (by decide),
    Function.iterate_succ_apply, sd 36864 11198 18432 5599 t (by decide),
    Function.iterate_succ_apply, sm 18432 5599 55296 16796 t (by decide),
    Function.iterate_succ_apply, sd 55296 16796 27648 8398 t (by decide),
    Function.iterate_succ_apply, sd 27648 8398 13824 4199 t (by decide),
    Function.iterate_succ_apply, sm 13824 4199 41472 12596 t (by decide),
    Function.iterate_succ_apply, sd 41472 12596 20736 6298 t (by decide),
    Function.iterate_succ_apply, sd 20736 6298 10368 3149 t (by decide),
    Function.iterate_succ_apply, sm 10368 3149 31104 9446 t (by decide),
    Function.iterate_succ_apply, sd 31104 9446 15552 4723 t (by decide),
    Function.iterate_succ_apply, sm 15552 4723 46656 14168 t (by decide),
    Function.iterate_succ_apply, sd 46656 14168 23328 7084 t (by decide),
    Function.iterate_succ_apply, sd 23328 7084 11664 3542 t (by decide),
    Function.iterate_succ_apply, sd 11664 3542 5832 1771 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2705 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2705) < 8192 * t + 2705 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2705 24576 8114 t (by decide),
    Function.iterate_succ_apply, sd 24576 8114 12288 4057 t (by decide),
    Function.iterate_succ_apply, sm 12288 4057 36864 12170 t (by decide),
    Function.iterate_succ_apply, sd 36864 12170 18432 6085 t (by decide),
    Function.iterate_succ_apply, sm 18432 6085 55296 18254 t (by decide),
    Function.iterate_succ_apply, sd 55296 18254 27648 9127 t (by decide),
    Function.iterate_succ_apply, sm 27648 9127 82944 27380 t (by decide),
    Function.iterate_succ_apply, sd 82944 27380 41472 13690 t (by decide),
    Function.iterate_succ_apply, sd 41472 13690 20736 6845 t (by decide),
    Function.iterate_succ_apply, sm 20736 6845 62208 20534 t (by decide),
    Function.iterate_succ_apply, sd 62208 20534 31104 10267 t (by decide),
    Function.iterate_succ_apply, sm 31104 10267 93312 30800 t (by decide),
    Function.iterate_succ_apply, sd 93312 30800 46656 15400 t (by decide),
    Function.iterate_succ_apply, sd 46656 15400 23328 7700 t (by decide),
    Function.iterate_succ_apply, sd 23328 7700 11664 3850 t (by decide),
    Function.iterate_succ_apply, sd 11664 3850 5832 1925 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2725 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2725) < 8192 * t + 2725 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2725 24576 8174 t (by decide),
    Function.iterate_succ_apply, sd 24576 8174 12288 4087 t (by decide),
    Function.iterate_succ_apply, sm 12288 4087 36864 12260 t (by decide),
    Function.iterate_succ_apply, sd 36864 12260 18432 6130 t (by decide),
    Function.iterate_succ_apply, sd 18432 6130 9216 3065 t (by decide),
    Function.iterate_succ_apply, sm 9216 3065 27648 9194 t (by decide),
    Function.iterate_succ_apply, sd 27648 9194 13824 4597 t (by decide),
    Function.iterate_succ_apply, sm 13824 4597 41472 13790 t (by decide),
    Function.iterate_succ_apply, sd 41472 13790 20736 6895 t (by decide),
    Function.iterate_succ_apply, sm 20736 6895 62208 20684 t (by decide),
    Function.iterate_succ_apply, sd 62208 20684 31104 10342 t (by decide),
    Function.iterate_succ_apply, sd 31104 10342 15552 5171 t (by decide),
    Function.iterate_succ_apply, sm 15552 5171 46656 15512 t (by decide),
    Function.iterate_succ_apply, sd 46656 15512 23328 7756 t (by decide),
    Function.iterate_succ_apply, sd 23328 7756 11664 3878 t (by decide),
    Function.iterate_succ_apply, sd 11664 3878 5832 1939 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3001 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3001) < 8192 * t + 3001 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3001 24576 9002 t (by decide),
    Function.iterate_succ_apply, sd 24576 9002 12288 4501 t (by decide),
    Function.iterate_succ_apply, sm 12288 4501 36864 13502 t (by decide),
    Function.iterate_succ_apply, sd 36864 13502 18432 6751 t (by decide),
    Function.iterate_succ_apply, sm 18432 6751 55296 20252 t (by decide),
    Function.iterate_succ_apply, sd 55296 20252 27648 10126 t (by decide),
    Function.iterate_succ_apply, sd 27648 10126 13824 5063 t (by decide),
    Function.iterate_succ_apply, sm 13824 5063 41472 15188 t (by decide),
    Function.iterate_succ_apply, sd 41472 15188 20736 7594 t (by decide),
    Function.iterate_succ_apply, sd 20736 7594 10368 3797 t (by decide),
    Function.iterate_succ_apply, sm 10368 3797 31104 11390 t (by decide),
    Function.iterate_succ_apply, sd 31104 11390 15552 5695 t (by decide),
    Function.iterate_succ_apply, sm 15552 5695 46656 17084 t (by decide),
    Function.iterate_succ_apply, sd 46656 17084 23328 8542 t (by decide),
    Function.iterate_succ_apply, sd 23328 8542 11664 4271 t (by decide),
    Function.iterate_succ_apply, sm 11664 4271 34992 12812 t (by decide),
    Function.iterate_succ_apply, sd 34992 12812 17496 6406 t (by decide),
    Function.iterate_succ_apply, sd 17496 6406 8748 3203 t (by decide),
    Function.iterate_succ_apply, sm 8748 3203 26244 9608 t (by decide),
    Function.iterate_succ_apply, sd 26244 9608 13122 4804 t (by decide),
    Function.iterate_succ_apply, sd 13122 4804 6561 2402 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3217 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3217) < 8192 * t + 3217 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3217 24576 9650 t (by decide),
    Function.iterate_succ_apply, sd 24576 9650 12288 4825 t (by decide),
    Function.iterate_succ_apply, sm 12288 4825 36864 14474 t (by decide),
    Function.iterate_succ_apply, sd 36864 14474 18432 7237 t (by decide),
    Function.iterate_succ_apply, sm 18432 7237 55296 21710 t (by decide),
    Function.iterate_succ_apply, sd 55296 21710 27648 10855 t (by decide),
    Function.iterate_succ_apply, sm 27648 10855 82944 32564 t (by decide),
    Function.iterate_succ_apply, sd 82944 32564 41472 16282 t (by decide),
    Function.iterate_succ_apply, sd 41472 16282 20736 8141 t (by decide),
    Function.iterate_succ_apply, sm 20736 8141 62208 24422 t (by decide),
    Function.iterate_succ_apply, sd 62208 24422 31104 12211 t (by decide),
    Function.iterate_succ_apply, sm 31104 12211 93312 36632 t (by decide),
    Function.iterate_succ_apply, sd 93312 36632 46656 18316 t (by decide),
    Function.iterate_succ_apply, sd 46656 18316 23328 9158 t (by decide),
    Function.iterate_succ_apply, sd 23328 9158 11664 4579 t (by decide),
    Function.iterate_succ_apply, sm 11664 4579 34992 13736 t (by decide),
    Function.iterate_succ_apply, sd 34992 13736 17496 6868 t (by decide),
    Function.iterate_succ_apply, sd 17496 6868 8748 3434 t (by decide),
    Function.iterate_succ_apply, sd 8748 3434 4374 1717 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3237 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3237) < 8192 * t + 3237 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3237 24576 9710 t (by decide),
    Function.iterate_succ_apply, sd 24576 9710 12288 4855 t (by decide),
    Function.iterate_succ_apply, sm 12288 4855 36864 14564 t (by decide),
    Function.iterate_succ_apply, sd 36864 14564 18432 7282 t (by decide),
    Function.iterate_succ_apply, sd 18432 7282 9216 3641 t (by decide),
    Function.iterate_succ_apply, sm 9216 3641 27648 10922 t (by decide),
    Function.iterate_succ_apply, sd 27648 10922 13824 5461 t (by decide),
    Function.iterate_succ_apply, sm 13824 5461 41472 16382 t (by decide),
    Function.iterate_succ_apply, sd 41472 16382 20736 8191 t (by decide),
    Function.iterate_succ_apply, sm 20736 8191 62208 24572 t (by decide),
    Function.iterate_succ_apply, sd 62208 24572 31104 12286 t (by decide),
    Function.iterate_succ_apply, sd 31104 12286 15552 6143 t (by decide),
    Function.iterate_succ_apply, sm 15552 6143 46656 18428 t (by decide),
    Function.iterate_succ_apply, sd 46656 18428 23328 9214 t (by decide),
    Function.iterate_succ_apply, sd 23328 9214 11664 4607 t (by decide),
    Function.iterate_succ_apply, sm 11664 4607 34992 13820 t (by decide),
    Function.iterate_succ_apply, sd 34992 13820 17496 6910 t (by decide),
    Function.iterate_succ_apply, sd 17496 6910 8748 3455 t (by decide),
    Function.iterate_succ_apply, sm 8748 3455 26244 10364 t (by decide),
    Function.iterate_succ_apply, sd 26244 10364 13122 5182 t (by decide),
    Function.iterate_succ_apply, sd 13122 5182 6561 2591 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3481 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3481) < 8192 * t + 3481 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3481 24576 10442 t (by decide),
    Function.iterate_succ_apply, sd 24576 10442 12288 5221 t (by decide),
    Function.iterate_succ_apply, sm 12288 5221 36864 15662 t (by decide),
    Function.iterate_succ_apply, sd 36864 15662 18432 7831 t (by decide),
    Function.iterate_succ_apply, sm 18432 7831 55296 23492 t (by decide),
    Function.iterate_succ_apply, sd 55296 23492 27648 11746 t (by decide),
    Function.iterate_succ_apply, sd 27648 11746 13824 5873 t (by decide),
    Function.iterate_succ_apply, sm 13824 5873 41472 17618 t (by decide),
    Function.iterate_succ_apply, sd 41472 17618 20736 8809 t (by decide),
    Function.iterate_succ_apply, sm 20736 8809 62208 26426 t (by decide),
    Function.iterate_succ_apply, sd 62208 26426 31104 13213 t (by decide),
    Function.iterate_succ_apply, sm 31104 13213 93312 39638 t (by decide),
    Function.iterate_succ_apply, sd 93312 39638 46656 19819 t (by decide),
    Function.iterate_succ_apply, sm 46656 19819 139968 59456 t (by decide),
    Function.iterate_succ_apply, sd 139968 59456 69984 29728 t (by decide),
    Function.iterate_succ_apply, sd 69984 29728 34992 14864 t (by decide),
    Function.iterate_succ_apply, sd 34992 14864 17496 7432 t (by decide),
    Function.iterate_succ_apply, sd 17496 7432 8748 3716 t (by decide),
    Function.iterate_succ_apply, sd 8748 3716 4374 1858 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3513 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3513) < 8192 * t + 3513 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3513 24576 10538 t (by decide),
    Function.iterate_succ_apply, sd 24576 10538 12288 5269 t (by decide),
    Function.iterate_succ_apply, sm 12288 5269 36864 15806 t (by decide),
    Function.iterate_succ_apply, sd 36864 15806 18432 7903 t (by decide),
    Function.iterate_succ_apply, sm 18432 7903 55296 23708 t (by decide),
    Function.iterate_succ_apply, sd 55296 23708 27648 11854 t (by decide),
    Function.iterate_succ_apply, sd 27648 11854 13824 5927 t (by decide),
    Function.iterate_succ_apply, sm 13824 5927 41472 17780 t (by decide),
    Function.iterate_succ_apply, sd 41472 17780 20736 8890 t (by decide),
    Function.iterate_succ_apply, sd 20736 8890 10368 4445 t (by decide),
    Function.iterate_succ_apply, sm 10368 4445 31104 13334 t (by decide),
    Function.iterate_succ_apply, sd 31104 13334 15552 6667 t (by decide),
    Function.iterate_succ_apply, sm 15552 6667 46656 20000 t (by decide),
    Function.iterate_succ_apply, sd 46656 20000 23328 10000 t (by decide),
    Function.iterate_succ_apply, sd 23328 10000 11664 5000 t (by decide),
    Function.iterate_succ_apply, sd 11664 5000 5832 2500 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3713 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3713) < 8192 * t + 3713 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3713 24576 11138 t (by decide),
    Function.iterate_succ_apply, sd 24576 11138 12288 5569 t (by decide),
    Function.iterate_succ_apply, sm 12288 5569 36864 16706 t (by decide),
    Function.iterate_succ_apply, sd 36864 16706 18432 8353 t (by decide),
    Function.iterate_succ_apply, sm 18432 8353 55296 25058 t (by decide),
    Function.iterate_succ_apply, sd 55296 25058 27648 12529 t (by decide),
    Function.iterate_succ_apply, sm 27648 12529 82944 37586 t (by decide),
    Function.iterate_succ_apply, sd 82944 37586 41472 18793 t (by decide),
    Function.iterate_succ_apply, sm 41472 18793 124416 56378 t (by decide),
    Function.iterate_succ_apply, sd 124416 56378 62208 28189 t (by decide),
    Function.iterate_succ_apply, sm 62208 28189 186624 84566 t (by decide),
    Function.iterate_succ_apply, sd 186624 84566 93312 42283 t (by decide),
    Function.iterate_succ_apply, sm 93312 42283 279936 126848 t (by decide),
    Function.iterate_succ_apply, sd 279936 126848 139968 63424 t (by decide),
    Function.iterate_succ_apply, sd 139968 63424 69984 31712 t (by decide),
    Function.iterate_succ_apply, sd 69984 31712 34992 15856 t (by decide),
    Function.iterate_succ_apply, sd 34992 15856 17496 7928 t (by decide),
    Function.iterate_succ_apply, sd 17496 7928 8748 3964 t (by decide),
    Function.iterate_succ_apply, sd 8748 3964 4374 1982 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3729 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3729) < 8192 * t + 3729 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3729 24576 11186 t (by decide),
    Function.iterate_succ_apply, sd 24576 11186 12288 5593 t (by decide),
    Function.iterate_succ_apply, sm 12288 5593 36864 16778 t (by decide),
    Function.iterate_succ_apply, sd 36864 16778 18432 8389 t (by decide),
    Function.iterate_succ_apply, sm 18432 8389 55296 25166 t (by decide),
    Function.iterate_succ_apply, sd 55296 25166 27648 12583 t (by decide),
    Function.iterate_succ_apply, sm 27648 12583 82944 37748 t (by decide),
    Function.iterate_succ_apply, sd 82944 37748 41472 18874 t (by decide),
    Function.iterate_succ_apply, sd 41472 18874 20736 9437 t (by decide),
    Function.iterate_succ_apply, sm 20736 9437 62208 28310 t (by decide),
    Function.iterate_succ_apply, sd 62208 28310 31104 14155 t (by decide),
    Function.iterate_succ_apply, sm 31104 14155 93312 42464 t (by decide),
    Function.iterate_succ_apply, sd 93312 42464 46656 21232 t (by decide),
    Function.iterate_succ_apply, sd 46656 21232 23328 10616 t (by decide),
    Function.iterate_succ_apply, sd 23328 10616 11664 5308 t (by decide),
    Function.iterate_succ_apply, sd 11664 5308 5832 2654 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3737 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3737) < 8192 * t + 3737 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3737 24576 11210 t (by decide),
    Function.iterate_succ_apply, sd 24576 11210 12288 5605 t (by decide),
    Function.iterate_succ_apply, sm 12288 5605 36864 16814 t (by decide),
    Function.iterate_succ_apply, sd 36864 16814 18432 8407 t (by decide),
    Function.iterate_succ_apply, sm 18432 8407 55296 25220 t (by decide),
    Function.iterate_succ_apply, sd 55296 25220 27648 12610 t (by decide),
    Function.iterate_succ_apply, sd 27648 12610 13824 6305 t (by decide),
    Function.iterate_succ_apply, sm 13824 6305 41472 18914 t (by decide),
    Function.iterate_succ_apply, sd 41472 18914 20736 9457 t (by decide),
    Function.iterate_succ_apply, sm 20736 9457 62208 28370 t (by decide),
    Function.iterate_succ_apply, sd 62208 28370 31104 14185 t (by decide),
    Function.iterate_succ_apply, sm 31104 14185 93312 42554 t (by decide),
    Function.iterate_succ_apply, sd 93312 42554 46656 21277 t (by decide),
    Function.iterate_succ_apply, sm 46656 21277 139968 63830 t (by decide),
    Function.iterate_succ_apply, sd 139968 63830 69984 31915 t (by decide),
    Function.iterate_succ_apply, sm 69984 31915 209952 95744 t (by decide),
    Function.iterate_succ_apply, sd 209952 95744 104976 47872 t (by decide),
    Function.iterate_succ_apply, sd 104976 47872 52488 23936 t (by decide),
    Function.iterate_succ_apply, sd 52488 23936 26244 11968 t (by decide),
    Function.iterate_succ_apply, sd 26244 11968 13122 5984 t (by decide),
    Function.iterate_succ_apply, sd 13122 5984 6561 2992 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3749 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3749) < 8192 * t + 3749 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3749 24576 11246 t (by decide),
    Function.iterate_succ_apply, sd 24576 11246 12288 5623 t (by decide),
    Function.iterate_succ_apply, sm 12288 5623 36864 16868 t (by decide),
    Function.iterate_succ_apply, sd 36864 16868 18432 8434 t (by decide),
    Function.iterate_succ_apply, sd 18432 8434 9216 4217 t (by decide),
    Function.iterate_succ_apply, sm 9216 4217 27648 12650 t (by decide),
    Function.iterate_succ_apply, sd 27648 12650 13824 6325 t (by decide),
    Function.iterate_succ_apply, sm 13824 6325 41472 18974 t (by decide),
    Function.iterate_succ_apply, sd 41472 18974 20736 9487 t (by decide),
    Function.iterate_succ_apply, sm 20736 9487 62208 28460 t (by decide),
    Function.iterate_succ_apply, sd 62208 28460 31104 14230 t (by decide),
    Function.iterate_succ_apply, sd 31104 14230 15552 7115 t (by decide),
    Function.iterate_succ_apply, sm 15552 7115 46656 21344 t (by decide),
    Function.iterate_succ_apply, sd 46656 21344 23328 10672 t (by decide),
    Function.iterate_succ_apply, sd 23328 10672 11664 5336 t (by decide),
    Function.iterate_succ_apply, sd 11664 5336 5832 2668 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3969 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3969) < 8192 * t + 3969 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3969 24576 11906 t (by decide),
    Function.iterate_succ_apply, sd 24576 11906 12288 5953 t (by decide),
    Function.iterate_succ_apply, sm 12288 5953 36864 17858 t (by decide),
    Function.iterate_succ_apply, sd 36864 17858 18432 8929 t (by decide),
    Function.iterate_succ_apply, sm 18432 8929 55296 26786 t (by decide),
    Function.iterate_succ_apply, sd 55296 26786 27648 13393 t (by decide),
    Function.iterate_succ_apply, sm 27648 13393 82944 40178 t (by decide),
    Function.iterate_succ_apply, sd 82944 40178 41472 20089 t (by decide),
    Function.iterate_succ_apply, sm 41472 20089 124416 60266 t (by decide),
    Function.iterate_succ_apply, sd 124416 60266 62208 30133 t (by decide),
    Function.iterate_succ_apply, sm 62208 30133 186624 90398 t (by decide),
    Function.iterate_succ_apply, sd 186624 90398 93312 45199 t (by decide),
    Function.iterate_succ_apply, sm 93312 45199 279936 135596 t (by decide),
    Function.iterate_succ_apply, sd 279936 135596 139968 67798 t (by decide),
    Function.iterate_succ_apply, sd 139968 67798 69984 33899 t (by decide),
    Function.iterate_succ_apply, sm 69984 33899 209952 101696 t (by decide),
    Function.iterate_succ_apply, sd 209952 101696 104976 50848 t (by decide),
    Function.iterate_succ_apply, sd 104976 50848 52488 25424 t (by decide),
    Function.iterate_succ_apply, sd 52488 25424 26244 12712 t (by decide),
    Function.iterate_succ_apply, sd 26244 12712 13122 6356 t (by decide),
    Function.iterate_succ_apply, sd 13122 6356 6561 3178 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3993 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3993) < 8192 * t + 3993 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3993 24576 11978 t (by decide),
    Function.iterate_succ_apply, sd 24576 11978 12288 5989 t (by decide),
    Function.iterate_succ_apply, sm 12288 5989 36864 17966 t (by decide),
    Function.iterate_succ_apply, sd 36864 17966 18432 8983 t (by decide),
    Function.iterate_succ_apply, sm 18432 8983 55296 26948 t (by decide),
    Function.iterate_succ_apply, sd 55296 26948 27648 13474 t (by decide),
    Function.iterate_succ_apply, sd 27648 13474 13824 6737 t (by decide),
    Function.iterate_succ_apply, sm 13824 6737 41472 20210 t (by decide),
    Function.iterate_succ_apply, sd 41472 20210 20736 10105 t (by decide),
    Function.iterate_succ_apply, sm 20736 10105 62208 30314 t (by decide),
    Function.iterate_succ_apply, sd 62208 30314 31104 15157 t (by decide),
    Function.iterate_succ_apply, sm 31104 15157 93312 45470 t (by decide),
    Function.iterate_succ_apply, sd 93312 45470 46656 22735 t (by decide),
    Function.iterate_succ_apply, sm 46656 22735 139968 68204 t (by decide),
    Function.iterate_succ_apply, sd 139968 68204 69984 34102 t (by decide),
    Function.iterate_succ_apply, sd 69984 34102 34992 17051 t (by decide),
    Function.iterate_succ_apply, sm 34992 17051 104976 51152 t (by decide),
    Function.iterate_succ_apply, sd 104976 51152 52488 25576 t (by decide),
    Function.iterate_succ_apply, sd 52488 25576 26244 12788 t (by decide),
    Function.iterate_succ_apply, sd 26244 12788 13122 6394 t (by decide),
    Function.iterate_succ_apply, sd 13122 6394 6561 3197 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4225 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4225) < 8192 * t + 4225 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4225 24576 12674 t (by decide),
    Function.iterate_succ_apply, sd 24576 12674 12288 6337 t (by decide),
    Function.iterate_succ_apply, sm 12288 6337 36864 19010 t (by decide),
    Function.iterate_succ_apply, sd 36864 19010 18432 9505 t (by decide),
    Function.iterate_succ_apply, sm 18432 9505 55296 28514 t (by decide),
    Function.iterate_succ_apply, sd 55296 28514 27648 14257 t (by decide),
    Function.iterate_succ_apply, sm 27648 14257 82944 42770 t (by decide),
    Function.iterate_succ_apply, sd 82944 42770 41472 21385 t (by decide),
    Function.iterate_succ_apply, sm 41472 21385 124416 64154 t (by decide),
    Function.iterate_succ_apply, sd 124416 64154 62208 32077 t (by decide),
    Function.iterate_succ_apply, sm 62208 32077 186624 96230 t (by decide),
    Function.iterate_succ_apply, sd 186624 96230 93312 48115 t (by decide),
    Function.iterate_succ_apply, sm 93312 48115 279936 144344 t (by decide),
    Function.iterate_succ_apply, sd 279936 144344 139968 72172 t (by decide),
    Function.iterate_succ_apply, sd 139968 72172 69984 36086 t (by decide),
    Function.iterate_succ_apply, sd 69984 36086 34992 18043 t (by decide),
    Function.iterate_succ_apply, sm 34992 18043 104976 54128 t (by decide),
    Function.iterate_succ_apply, sd 104976 54128 52488 27064 t (by decide),
    Function.iterate_succ_apply, sd 52488 27064 26244 13532 t (by decide),
    Function.iterate_succ_apply, sd 26244 13532 13122 6766 t (by decide),
    Function.iterate_succ_apply, sd 13122 6766 6561 3383 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4281 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4281) < 8192 * t + 4281 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4281 24576 12842 t (by decide),
    Function.iterate_succ_apply, sd 24576 12842 12288 6421 t (by decide),
    Function.iterate_succ_apply, sm 12288 6421 36864 19262 t (by decide),
    Function.iterate_succ_apply, sd 36864 19262 18432 9631 t (by decide),
    Function.iterate_succ_apply, sm 18432 9631 55296 28892 t (by decide),
    Function.iterate_succ_apply, sd 55296 28892 27648 14446 t (by decide),
    Function.iterate_succ_apply, sd 27648 14446 13824 7223 t (by decide),
    Function.iterate_succ_apply, sm 13824 7223 41472 21668 t (by decide),
    Function.iterate_succ_apply, sd 41472 21668 20736 10834 t (by decide),
    Function.iterate_succ_apply, sd 20736 10834 10368 5417 t (by decide),
    Function.iterate_succ_apply, sm 10368 5417 31104 16250 t (by decide),
    Function.iterate_succ_apply, sd 31104 16250 15552 8125 t (by decide),
    Function.iterate_succ_apply, sm 15552 8125 46656 24374 t (by decide),
    Function.iterate_succ_apply, sd 46656 24374 23328 12187 t (by decide),
    Function.iterate_succ_apply, sm 23328 12187 69984 36560 t (by decide),
    Function.iterate_succ_apply, sd 69984 36560 34992 18280 t (by decide),
    Function.iterate_succ_apply, sd 34992 18280 17496 9140 t (by decide),
    Function.iterate_succ_apply, sd 17496 9140 8748 4570 t (by decide),
    Function.iterate_succ_apply, sd 8748 4570 4374 2285 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4505 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4505) < 8192 * t + 4505 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4505 24576 13514 t (by decide),
    Function.iterate_succ_apply, sd 24576 13514 12288 6757 t (by decide),
    Function.iterate_succ_apply, sm 12288 6757 36864 20270 t (by decide),
    Function.iterate_succ_apply, sd 36864 20270 18432 10135 t (by decide),
    Function.iterate_succ_apply, sm 18432 10135 55296 30404 t (by decide),
    Function.iterate_succ_apply, sd 55296 30404 27648 15202 t (by decide),
    Function.iterate_succ_apply, sd 27648 15202 13824 7601 t (by decide),
    Function.iterate_succ_apply, sm 13824 7601 41472 22802 t (by decide),
    Function.iterate_succ_apply, sd 41472 22802 20736 11401 t (by decide),
    Function.iterate_succ_apply, sm 20736 11401 62208 34202 t (by decide),
    Function.iterate_succ_apply, sd 62208 34202 31104 17101 t (by decide),
    Function.iterate_succ_apply, sm 31104 17101 93312 51302 t (by decide),
    Function.iterate_succ_apply, sd 93312 51302 46656 25651 t (by decide),
    Function.iterate_succ_apply, sm 46656 25651 139968 76952 t (by decide),
    Function.iterate_succ_apply, sd 139968 76952 69984 38476 t (by decide),
    Function.iterate_succ_apply, sd 69984 38476 34992 19238 t (by decide),
    Function.iterate_succ_apply, sd 34992 19238 17496 9619 t (by decide),
    Function.iterate_succ_apply, sm 17496 9619 52488 28856 t (by decide),
    Function.iterate_succ_apply, sd 52488 28856 26244 14428 t (by decide),
    Function.iterate_succ_apply, sd 26244 14428 13122 7214 t (by decide),
    Function.iterate_succ_apply, sd 13122 7214 6561 3607 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4517 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4517) < 8192 * t + 4517 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4517 24576 13550 t (by decide),
    Function.iterate_succ_apply, sd 24576 13550 12288 6775 t (by decide),
    Function.iterate_succ_apply, sm 12288 6775 36864 20324 t (by decide),
    Function.iterate_succ_apply, sd 36864 20324 18432 10162 t (by decide),
    Function.iterate_succ_apply, sd 18432 10162 9216 5081 t (by decide),
    Function.iterate_succ_apply, sm 9216 5081 27648 15242 t (by decide),
    Function.iterate_succ_apply, sd 27648 15242 13824 7621 t (by decide),
    Function.iterate_succ_apply, sm 13824 7621 41472 22862 t (by decide),
    Function.iterate_succ_apply, sd 41472 22862 20736 11431 t (by decide),
    Function.iterate_succ_apply, sm 20736 11431 62208 34292 t (by decide),
    Function.iterate_succ_apply, sd 62208 34292 31104 17146 t (by decide),
    Function.iterate_succ_apply, sd 31104 17146 15552 8573 t (by decide),
    Function.iterate_succ_apply, sm 15552 8573 46656 25718 t (by decide),
    Function.iterate_succ_apply, sd 46656 25718 23328 12859 t (by decide),
    Function.iterate_succ_apply, sm 23328 12859 69984 38576 t (by decide),
    Function.iterate_succ_apply, sd 69984 38576 34992 19288 t (by decide),
    Function.iterate_succ_apply, sd 34992 19288 17496 9644 t (by decide),
    Function.iterate_succ_apply, sd 17496 9644 8748 4822 t (by decide),
    Function.iterate_succ_apply, sd 8748 4822 4374 2411 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4537 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4537) < 8192 * t + 4537 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4537 24576 13610 t (by decide),
    Function.iterate_succ_apply, sd 24576 13610 12288 6805 t (by decide),
    Function.iterate_succ_apply, sm 12288 6805 36864 20414 t (by decide),
    Function.iterate_succ_apply, sd 36864 20414 18432 10207 t (by decide),
    Function.iterate_succ_apply, sm 18432 10207 55296 30620 t (by decide),
    Function.iterate_succ_apply, sd 55296 30620 27648 15310 t (by decide),
    Function.iterate_succ_apply, sd 27648 15310 13824 7655 t (by decide),
    Function.iterate_succ_apply, sm 13824 7655 41472 22964 t (by decide),
    Function.iterate_succ_apply, sd 41472 22964 20736 11482 t (by decide),
    Function.iterate_succ_apply, sd 20736 11482 10368 5741 t (by decide),
    Function.iterate_succ_apply, sm 10368 5741 31104 17222 t (by decide),
    Function.iterate_succ_apply, sd 31104 17222 15552 8611 t (by decide),
    Function.iterate_succ_apply, sm 15552 8611 46656 25832 t (by decide),
    Function.iterate_succ_apply, sd 46656 25832 23328 12916 t (by decide),
    Function.iterate_succ_apply, sd 23328 12916 11664 6458 t (by decide),
    Function.iterate_succ_apply, sd 11664 6458 5832 3229 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4737 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4737) < 8192 * t + 4737 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4737 24576 14210 t (by decide),
    Function.iterate_succ_apply, sd 24576 14210 12288 7105 t (by decide),
    Function.iterate_succ_apply, sm 12288 7105 36864 21314 t (by decide),
    Function.iterate_succ_apply, sd 36864 21314 18432 10657 t (by decide),
    Function.iterate_succ_apply, sm 18432 10657 55296 31970 t (by decide),
    Function.iterate_succ_apply, sd 55296 31970 27648 15985 t (by decide),
    Function.iterate_succ_apply, sm 27648 15985 82944 47954 t (by decide),
    Function.iterate_succ_apply, sd 82944 47954 41472 23977 t (by decide),
    Function.iterate_succ_apply, sm 41472 23977 124416 71930 t (by decide),
    Function.iterate_succ_apply, sd 124416 71930 62208 35965 t (by decide),
    Function.iterate_succ_apply, sm 62208 35965 186624 107894 t (by decide),
    Function.iterate_succ_apply, sd 186624 107894 93312 53947 t (by decide),
    Function.iterate_succ_apply, sm 93312 53947 279936 161840 t (by decide),
    Function.iterate_succ_apply, sd 279936 161840 139968 80920 t (by decide),
    Function.iterate_succ_apply, sd 139968 80920 69984 40460 t (by decide),
    Function.iterate_succ_apply, sd 69984 40460 34992 20230 t (by decide),
    Function.iterate_succ_apply, sd 34992 20230 17496 10115 t (by decide),
    Function.iterate_succ_apply, sm 17496 10115 52488 30344 t (by decide),
    Function.iterate_succ_apply, sd 52488 30344 26244 15172 t (by decide),
    Function.iterate_succ_apply, sd 26244 15172 13122 7586 t (by decide),
    Function.iterate_succ_apply, sd 13122 7586 6561 3793 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4753 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4753) < 8192 * t + 4753 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4753 24576 14258 t (by decide),
    Function.iterate_succ_apply, sd 24576 14258 12288 7129 t (by decide),
    Function.iterate_succ_apply, sm 12288 7129 36864 21386 t (by decide),
    Function.iterate_succ_apply, sd 36864 21386 18432 10693 t (by decide),
    Function.iterate_succ_apply, sm 18432 10693 55296 32078 t (by decide),
    Function.iterate_succ_apply, sd 55296 32078 27648 16039 t (by decide),
    Function.iterate_succ_apply, sm 27648 16039 82944 48116 t (by decide),
    Function.iterate_succ_apply, sd 82944 48116 41472 24058 t (by decide),
    Function.iterate_succ_apply, sd 41472 24058 20736 12029 t (by decide),
    Function.iterate_succ_apply, sm 20736 12029 62208 36086 t (by decide),
    Function.iterate_succ_apply, sd 62208 36086 31104 18043 t (by decide),
    Function.iterate_succ_apply, sm 31104 18043 93312 54128 t (by decide),
    Function.iterate_succ_apply, sd 93312 54128 46656 27064 t (by decide),
    Function.iterate_succ_apply, sd 46656 27064 23328 13532 t (by decide),
    Function.iterate_succ_apply, sd 23328 13532 11664 6766 t (by decide),
    Function.iterate_succ_apply, sd 11664 6766 5832 3383 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4773 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4773) < 8192 * t + 4773 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4773 24576 14318 t (by decide),
    Function.iterate_succ_apply, sd 24576 14318 12288 7159 t (by decide),
    Function.iterate_succ_apply, sm 12288 7159 36864 21476 t (by decide),
    Function.iterate_succ_apply, sd 36864 21476 18432 10738 t (by decide),
    Function.iterate_succ_apply, sd 18432 10738 9216 5369 t (by decide),
    Function.iterate_succ_apply, sm 9216 5369 27648 16106 t (by decide),
    Function.iterate_succ_apply, sd 27648 16106 13824 8053 t (by decide),
    Function.iterate_succ_apply, sm 13824 8053 41472 24158 t (by decide),
    Function.iterate_succ_apply, sd 41472 24158 20736 12079 t (by decide),
    Function.iterate_succ_apply, sm 20736 12079 62208 36236 t (by decide),
    Function.iterate_succ_apply, sd 62208 36236 31104 18118 t (by decide),
    Function.iterate_succ_apply, sd 31104 18118 15552 9059 t (by decide),
    Function.iterate_succ_apply, sm 15552 9059 46656 27176 t (by decide),
    Function.iterate_succ_apply, sd 46656 27176 23328 13588 t (by decide),
    Function.iterate_succ_apply, sd 23328 13588 11664 6794 t (by decide),
    Function.iterate_succ_apply, sd 11664 6794 5832 3397 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5049 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5049) < 8192 * t + 5049 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5049 24576 15146 t (by decide),
    Function.iterate_succ_apply, sd 24576 15146 12288 7573 t (by decide),
    Function.iterate_succ_apply, sm 12288 7573 36864 22718 t (by decide),
    Function.iterate_succ_apply, sd 36864 22718 18432 11359 t (by decide),
    Function.iterate_succ_apply, sm 18432 11359 55296 34076 t (by decide),
    Function.iterate_succ_apply, sd 55296 34076 27648 17038 t (by decide),
    Function.iterate_succ_apply, sd 27648 17038 13824 8519 t (by decide),
    Function.iterate_succ_apply, sm 13824 8519 41472 25556 t (by decide),
    Function.iterate_succ_apply, sd 41472 25556 20736 12778 t (by decide),
    Function.iterate_succ_apply, sd 20736 12778 10368 6389 t (by decide),
    Function.iterate_succ_apply, sm 10368 6389 31104 19166 t (by decide),
    Function.iterate_succ_apply, sd 31104 19166 15552 9583 t (by decide),
    Function.iterate_succ_apply, sm 15552 9583 46656 28748 t (by decide),
    Function.iterate_succ_apply, sd 46656 28748 23328 14374 t (by decide),
    Function.iterate_succ_apply, sd 23328 14374 11664 7187 t (by decide),
    Function.iterate_succ_apply, sm 11664 7187 34992 21560 t (by decide),
    Function.iterate_succ_apply, sd 34992 21560 17496 10780 t (by decide),
    Function.iterate_succ_apply, sd 17496 10780 8748 5390 t (by decide),
    Function.iterate_succ_apply, sd 8748 5390 4374 2695 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5285 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5285) < 8192 * t + 5285 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5285 24576 15854 t (by decide),
    Function.iterate_succ_apply, sd 24576 15854 12288 7927 t (by decide),
    Function.iterate_succ_apply, sm 12288 7927 36864 23780 t (by decide),
    Function.iterate_succ_apply, sd 36864 23780 18432 11890 t (by decide),
    Function.iterate_succ_apply, sd 18432 11890 9216 5945 t (by decide),
    Function.iterate_succ_apply, sm 9216 5945 27648 17834 t (by decide),
    Function.iterate_succ_apply, sd 27648 17834 13824 8917 t (by decide),
    Function.iterate_succ_apply, sm 13824 8917 41472 26750 t (by decide),
    Function.iterate_succ_apply, sd 41472 26750 20736 13375 t (by decide),
    Function.iterate_succ_apply, sm 20736 13375 62208 40124 t (by decide),
    Function.iterate_succ_apply, sd 62208 40124 31104 20062 t (by decide),
    Function.iterate_succ_apply, sd 31104 20062 15552 10031 t (by decide),
    Function.iterate_succ_apply, sm 15552 10031 46656 30092 t (by decide),
    Function.iterate_succ_apply, sd 46656 30092 23328 15046 t (by decide),
    Function.iterate_succ_apply, sd 23328 15046 11664 7523 t (by decide),
    Function.iterate_succ_apply, sm 11664 7523 34992 22568 t (by decide),
    Function.iterate_succ_apply, sd 34992 22568 17496 11284 t (by decide),
    Function.iterate_succ_apply, sd 17496 11284 8748 5642 t (by decide),
    Function.iterate_succ_apply, sd 8748 5642 4374 2821 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5529 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5529) < 8192 * t + 5529 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5529 24576 16586 t (by decide),
    Function.iterate_succ_apply, sd 24576 16586 12288 8293 t (by decide),
    Function.iterate_succ_apply, sm 12288 8293 36864 24878 t (by decide),
    Function.iterate_succ_apply, sd 36864 24878 18432 12439 t (by decide),
    Function.iterate_succ_apply, sm 18432 12439 55296 37316 t (by decide),
    Function.iterate_succ_apply, sd 55296 37316 27648 18658 t (by decide),
    Function.iterate_succ_apply, sd 27648 18658 13824 9329 t (by decide),
    Function.iterate_succ_apply, sm 13824 9329 41472 27986 t (by decide),
    Function.iterate_succ_apply, sd 41472 27986 20736 13993 t (by decide),
    Function.iterate_succ_apply, sm 20736 13993 62208 41978 t (by decide),
    Function.iterate_succ_apply, sd 62208 41978 31104 20989 t (by decide),
    Function.iterate_succ_apply, sm 31104 20989 93312 62966 t (by decide),
    Function.iterate_succ_apply, sd 93312 62966 46656 31483 t (by decide),
    Function.iterate_succ_apply, sm 46656 31483 139968 94448 t (by decide),
    Function.iterate_succ_apply, sd 139968 94448 69984 47224 t (by decide),
    Function.iterate_succ_apply, sd 69984 47224 34992 23612 t (by decide),
    Function.iterate_succ_apply, sd 34992 23612 17496 11806 t (by decide),
    Function.iterate_succ_apply, sd 17496 11806 8748 5903 t (by decide),
    Function.iterate_succ_apply, sm 8748 5903 26244 17708 t (by decide),
    Function.iterate_succ_apply, sd 26244 17708 13122 8854 t (by decide),
    Function.iterate_succ_apply, sd 13122 8854 6561 4427 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5561 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5561) < 8192 * t + 5561 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5561 24576 16682 t (by decide),
    Function.iterate_succ_apply, sd 24576 16682 12288 8341 t (by decide),
    Function.iterate_succ_apply, sm 12288 8341 36864 25022 t (by decide),
    Function.iterate_succ_apply, sd 36864 25022 18432 12511 t (by decide),
    Function.iterate_succ_apply, sm 18432 12511 55296 37532 t (by decide),
    Function.iterate_succ_apply, sd 55296 37532 27648 18766 t (by decide),
    Function.iterate_succ_apply, sd 27648 18766 13824 9383 t (by decide),
    Function.iterate_succ_apply, sm 13824 9383 41472 28148 t (by decide),
    Function.iterate_succ_apply, sd 41472 28148 20736 14074 t (by decide),
    Function.iterate_succ_apply, sd 20736 14074 10368 7037 t (by decide),
    Function.iterate_succ_apply, sm 10368 7037 31104 21110 t (by decide),
    Function.iterate_succ_apply, sd 31104 21110 15552 10555 t (by decide),
    Function.iterate_succ_apply, sm 15552 10555 46656 31664 t (by decide),
    Function.iterate_succ_apply, sd 46656 31664 23328 15832 t (by decide),
    Function.iterate_succ_apply, sd 23328 15832 11664 7916 t (by decide),
    Function.iterate_succ_apply, sd 11664 7916 5832 3958 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5761 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5761) < 8192 * t + 5761 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5761 24576 17282 t (by decide),
    Function.iterate_succ_apply, sd 24576 17282 12288 8641 t (by decide),
    Function.iterate_succ_apply, sm 12288 8641 36864 25922 t (by decide),
    Function.iterate_succ_apply, sd 36864 25922 18432 12961 t (by decide),
    Function.iterate_succ_apply, sm 18432 12961 55296 38882 t (by decide),
    Function.iterate_succ_apply, sd 55296 38882 27648 19441 t (by decide),
    Function.iterate_succ_apply, sm 27648 19441 82944 58322 t (by decide),
    Function.iterate_succ_apply, sd 82944 58322 41472 29161 t (by decide),
    Function.iterate_succ_apply, sm 41472 29161 124416 87482 t (by decide),
    Function.iterate_succ_apply, sd 124416 87482 62208 43741 t (by decide),
    Function.iterate_succ_apply, sm 62208 43741 186624 131222 t (by decide),
    Function.iterate_succ_apply, sd 186624 131222 93312 65611 t (by decide),
    Function.iterate_succ_apply, sm 93312 65611 279936 196832 t (by decide),
    Function.iterate_succ_apply, sd 279936 196832 139968 98416 t (by decide),
    Function.iterate_succ_apply, sd 139968 98416 69984 49208 t (by decide),
    Function.iterate_succ_apply, sd 69984 49208 34992 24604 t (by decide),
    Function.iterate_succ_apply, sd 34992 24604 17496 12302 t (by decide),
    Function.iterate_succ_apply, sd 17496 12302 8748 6151 t (by decide),
    Function.iterate_succ_apply, sm 8748 6151 26244 18452 t (by decide),
    Function.iterate_succ_apply, sd 26244 18452 13122 9226 t (by decide),
    Function.iterate_succ_apply, sd 13122 9226 6561 4613 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5777 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5777) < 8192 * t + 5777 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5777 24576 17330 t (by decide),
    Function.iterate_succ_apply, sd 24576 17330 12288 8665 t (by decide),
    Function.iterate_succ_apply, sm 12288 8665 36864 25994 t (by decide),
    Function.iterate_succ_apply, sd 36864 25994 18432 12997 t (by decide),
    Function.iterate_succ_apply, sm 18432 12997 55296 38990 t (by decide),
    Function.iterate_succ_apply, sd 55296 38990 27648 19495 t (by decide),
    Function.iterate_succ_apply, sm 27648 19495 82944 58484 t (by decide),
    Function.iterate_succ_apply, sd 82944 58484 41472 29242 t (by decide),
    Function.iterate_succ_apply, sd 41472 29242 20736 14621 t (by decide),
    Function.iterate_succ_apply, sm 20736 14621 62208 43862 t (by decide),
    Function.iterate_succ_apply, sd 62208 43862 31104 21931 t (by decide),
    Function.iterate_succ_apply, sm 31104 21931 93312 65792 t (by decide),
    Function.iterate_succ_apply, sd 93312 65792 46656 32896 t (by decide),
    Function.iterate_succ_apply, sd 46656 32896 23328 16448 t (by decide),
    Function.iterate_succ_apply, sd 23328 16448 11664 8224 t (by decide),
    Function.iterate_succ_apply, sd 11664 8224 5832 4112 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5797 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5797) < 8192 * t + 5797 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5797 24576 17390 t (by decide),
    Function.iterate_succ_apply, sd 24576 17390 12288 8695 t (by decide),
    Function.iterate_succ_apply, sm 12288 8695 36864 26084 t (by decide),
    Function.iterate_succ_apply, sd 36864 26084 18432 13042 t (by decide),
    Function.iterate_succ_apply, sd 18432 13042 9216 6521 t (by decide),
    Function.iterate_succ_apply, sm 9216 6521 27648 19562 t (by decide),
    Function.iterate_succ_apply, sd 27648 19562 13824 9781 t (by decide),
    Function.iterate_succ_apply, sm 13824 9781 41472 29342 t (by decide),
    Function.iterate_succ_apply, sd 41472 29342 20736 14671 t (by decide),
    Function.iterate_succ_apply, sm 20736 14671 62208 44012 t (by decide),
    Function.iterate_succ_apply, sd 62208 44012 31104 22006 t (by decide),
    Function.iterate_succ_apply, sd 31104 22006 15552 11003 t (by decide),
    Function.iterate_succ_apply, sm 15552 11003 46656 33008 t (by decide),
    Function.iterate_succ_apply, sd 46656 33008 23328 16504 t (by decide),
    Function.iterate_succ_apply, sd 23328 16504 11664 8252 t (by decide),
    Function.iterate_succ_apply, sd 11664 8252 5832 4126 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6545 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6545) < 8192 * t + 6545 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6545 24576 19634 t (by decide),
    Function.iterate_succ_apply, sd 24576 19634 12288 9817 t (by decide),
    Function.iterate_succ_apply, sm 12288 9817 36864 29450 t (by decide),
    Function.iterate_succ_apply, sd 36864 29450 18432 14725 t (by decide),
    Function.iterate_succ_apply, sm 18432 14725 55296 44174 t (by decide),
    Function.iterate_succ_apply, sd 55296 44174 27648 22087 t (by decide),
    Function.iterate_succ_apply, sm 27648 22087 82944 66260 t (by decide),
    Function.iterate_succ_apply, sd 82944 66260 41472 33130 t (by decide),
    Function.iterate_succ_apply, sd 41472 33130 20736 16565 t (by decide),
    Function.iterate_succ_apply, sm 20736 16565 62208 49694 t (by decide),
    Function.iterate_succ_apply, sd 62208 49694 31104 24847 t (by decide),
    Function.iterate_succ_apply, sm 31104 24847 93312 74540 t (by decide),
    Function.iterate_succ_apply, sd 93312 74540 46656 37270 t (by decide),
    Function.iterate_succ_apply, sd 46656 37270 23328 18635 t (by decide),
    Function.iterate_succ_apply, sm 23328 18635 69984 55904 t (by decide),
    Function.iterate_succ_apply, sd 69984 55904 34992 27952 t (by decide),
    Function.iterate_succ_apply, sd 34992 27952 17496 13976 t (by decide),
    Function.iterate_succ_apply, sd 17496 13976 8748 6988 t (by decide),
    Function.iterate_succ_apply, sd 8748 6988 4374 3494 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6585 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6585) < 8192 * t + 6585 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6585 24576 19754 t (by decide),
    Function.iterate_succ_apply, sd 24576 19754 12288 9877 t (by decide),
    Function.iterate_succ_apply, sm 12288 9877 36864 29630 t (by decide),
    Function.iterate_succ_apply, sd 36864 29630 18432 14815 t (by decide),
    Function.iterate_succ_apply, sm 18432 14815 55296 44444 t (by decide),
    Function.iterate_succ_apply, sd 55296 44444 27648 22222 t (by decide),
    Function.iterate_succ_apply, sd 27648 22222 13824 11111 t (by decide),
    Function.iterate_succ_apply, sm 13824 11111 41472 33332 t (by decide),
    Function.iterate_succ_apply, sd 41472 33332 20736 16666 t (by decide),
    Function.iterate_succ_apply, sd 20736 16666 10368 8333 t (by decide),
    Function.iterate_succ_apply, sm 10368 8333 31104 24998 t (by decide),
    Function.iterate_succ_apply, sd 31104 24998 15552 12499 t (by decide),
    Function.iterate_succ_apply, sm 15552 12499 46656 37496 t (by decide),
    Function.iterate_succ_apply, sd 46656 37496 23328 18748 t (by decide),
    Function.iterate_succ_apply, sd 23328 18748 11664 9374 t (by decide),
    Function.iterate_succ_apply, sd 11664 9374 5832 4687 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6801 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6801) < 8192 * t + 6801 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6801 24576 20402 t (by decide),
    Function.iterate_succ_apply, sd 24576 20402 12288 10201 t (by decide),
    Function.iterate_succ_apply, sm 12288 10201 36864 30602 t (by decide),
    Function.iterate_succ_apply, sd 36864 30602 18432 15301 t (by decide),
    Function.iterate_succ_apply, sm 18432 15301 55296 45902 t (by decide),
    Function.iterate_succ_apply, sd 55296 45902 27648 22951 t (by decide),
    Function.iterate_succ_apply, sm 27648 22951 82944 68852 t (by decide),
    Function.iterate_succ_apply, sd 82944 68852 41472 34426 t (by decide),
    Function.iterate_succ_apply, sd 41472 34426 20736 17213 t (by decide),
    Function.iterate_succ_apply, sm 20736 17213 62208 51638 t (by decide),
    Function.iterate_succ_apply, sd 62208 51638 31104 25819 t (by decide),
    Function.iterate_succ_apply, sm 31104 25819 93312 77456 t (by decide),
    Function.iterate_succ_apply, sd 93312 77456 46656 38728 t (by decide),
    Function.iterate_succ_apply, sd 46656 38728 23328 19364 t (by decide),
    Function.iterate_succ_apply, sd 23328 19364 11664 9682 t (by decide),
    Function.iterate_succ_apply, sd 11664 9682 5832 4841 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6821 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6821) < 8192 * t + 6821 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6821 24576 20462 t (by decide),
    Function.iterate_succ_apply, sd 24576 20462 12288 10231 t (by decide),
    Function.iterate_succ_apply, sm 12288 10231 36864 30692 t (by decide),
    Function.iterate_succ_apply, sd 36864 30692 18432 15346 t (by decide),
    Function.iterate_succ_apply, sd 18432 15346 9216 7673 t (by decide),
    Function.iterate_succ_apply, sm 9216 7673 27648 23018 t (by decide),
    Function.iterate_succ_apply, sd 27648 23018 13824 11509 t (by decide),
    Function.iterate_succ_apply, sm 13824 11509 41472 34526 t (by decide),
    Function.iterate_succ_apply, sd 41472 34526 20736 17263 t (by decide),
    Function.iterate_succ_apply, sm 20736 17263 62208 51788 t (by decide),
    Function.iterate_succ_apply, sd 62208 51788 31104 25894 t (by decide),
    Function.iterate_succ_apply, sd 31104 25894 15552 12947 t (by decide),
    Function.iterate_succ_apply, sm 15552 12947 46656 38840 t (by decide),
    Function.iterate_succ_apply, sd 46656 38840 23328 19420 t (by decide),
    Function.iterate_succ_apply, sd 23328 19420 11664 9710 t (by decide),
    Function.iterate_succ_apply, sd 11664 9710 5832 4855 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7057 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7057) < 8192 * t + 7057 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7057 24576 21170 t (by decide),
    Function.iterate_succ_apply, sd 24576 21170 12288 10585 t (by decide),
    Function.iterate_succ_apply, sm 12288 10585 36864 31754 t (by decide),
    Function.iterate_succ_apply, sd 36864 31754 18432 15877 t (by decide),
    Function.iterate_succ_apply, sm 18432 15877 55296 47630 t (by decide),
    Function.iterate_succ_apply, sd 55296 47630 27648 23815 t (by decide),
    Function.iterate_succ_apply, sm 27648 23815 82944 71444 t (by decide),
    Function.iterate_succ_apply, sd 82944 71444 41472 35722 t (by decide),
    Function.iterate_succ_apply, sd 41472 35722 20736 17861 t (by decide),
    Function.iterate_succ_apply, sm 20736 17861 62208 53582 t (by decide),
    Function.iterate_succ_apply, sd 62208 53582 31104 26791 t (by decide),
    Function.iterate_succ_apply, sm 31104 26791 93312 80372 t (by decide),
    Function.iterate_succ_apply, sd 93312 80372 46656 40186 t (by decide),
    Function.iterate_succ_apply, sd 46656 40186 23328 20093 t (by decide),
    Function.iterate_succ_apply, sm 23328 20093 69984 60278 t (by decide),
    Function.iterate_succ_apply, sd 69984 60278 34992 30139 t (by decide),
    Function.iterate_succ_apply, sm 34992 30139 104976 90416 t (by decide),
    Function.iterate_succ_apply, sd 104976 90416 52488 45208 t (by decide),
    Function.iterate_succ_apply, sd 52488 45208 26244 22604 t (by decide),
    Function.iterate_succ_apply, sd 26244 22604 13122 11302 t (by decide),
    Function.iterate_succ_apply, sd 13122 11302 6561 5651 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7313 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7313) < 8192 * t + 7313 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7313 24576 21938 t (by decide),
    Function.iterate_succ_apply, sd 24576 21938 12288 10969 t (by decide),
    Function.iterate_succ_apply, sm 12288 10969 36864 32906 t (by decide),
    Function.iterate_succ_apply, sd 36864 32906 18432 16453 t (by decide),
    Function.iterate_succ_apply, sm 18432 16453 55296 49358 t (by decide),
    Function.iterate_succ_apply, sd 55296 49358 27648 24679 t (by decide),
    Function.iterate_succ_apply, sm 27648 24679 82944 74036 t (by decide),
    Function.iterate_succ_apply, sd 82944 74036 41472 37018 t (by decide),
    Function.iterate_succ_apply, sd 41472 37018 20736 18509 t (by decide),
    Function.iterate_succ_apply, sm 20736 18509 62208 55526 t (by decide),
    Function.iterate_succ_apply, sd 62208 55526 31104 27763 t (by decide),
    Function.iterate_succ_apply, sm 31104 27763 93312 83288 t (by decide),
    Function.iterate_succ_apply, sd 93312 83288 46656 41644 t (by decide),
    Function.iterate_succ_apply, sd 46656 41644 23328 20822 t (by decide),
    Function.iterate_succ_apply, sd 23328 20822 11664 10411 t (by decide),
    Function.iterate_succ_apply, sm 11664 10411 34992 31232 t (by decide),
    Function.iterate_succ_apply, sd 34992 31232 17496 15616 t (by decide),
    Function.iterate_succ_apply, sd 17496 15616 8748 7808 t (by decide),
    Function.iterate_succ_apply, sd 8748 7808 4374 3904 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7569 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7569) < 8192 * t + 7569 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7569 24576 22706 t (by decide),
    Function.iterate_succ_apply, sd 24576 22706 12288 11353 t (by decide),
    Function.iterate_succ_apply, sm 12288 11353 36864 34058 t (by decide),
    Function.iterate_succ_apply, sd 36864 34058 18432 17029 t (by decide),
    Function.iterate_succ_apply, sm 18432 17029 55296 51086 t (by decide),
    Function.iterate_succ_apply, sd 55296 51086 27648 25543 t (by decide),
    Function.iterate_succ_apply, sm 27648 25543 82944 76628 t (by decide),
    Function.iterate_succ_apply, sd 82944 76628 41472 38314 t (by decide),
    Function.iterate_succ_apply, sd 41472 38314 20736 19157 t (by decide),
    Function.iterate_succ_apply, sm 20736 19157 62208 57470 t (by decide),
    Function.iterate_succ_apply, sd 62208 57470 31104 28735 t (by decide),
    Function.iterate_succ_apply, sm 31104 28735 93312 86204 t (by decide),
    Function.iterate_succ_apply, sd 93312 86204 46656 43102 t (by decide),
    Function.iterate_succ_apply, sd 46656 43102 23328 21551 t (by decide),
    Function.iterate_succ_apply, sm 23328 21551 69984 64652 t (by decide),
    Function.iterate_succ_apply, sd 69984 64652 34992 32326 t (by decide),
    Function.iterate_succ_apply, sd 34992 32326 17496 16163 t (by decide),
    Function.iterate_succ_apply, sm 17496 16163 52488 48488 t (by decide),
    Function.iterate_succ_apply, sd 52488 48488 26244 24244 t (by decide),
    Function.iterate_succ_apply, sd 26244 24244 13122 12122 t (by decide),
    Function.iterate_succ_apply, sd 13122 12122 6561 6061 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7577 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7577) < 8192 * t + 7577 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7577 24576 22730 t (by decide),
    Function.iterate_succ_apply, sd 24576 22730 12288 11365 t (by decide),
    Function.iterate_succ_apply, sm 12288 11365 36864 34094 t (by decide),
    Function.iterate_succ_apply, sd 36864 34094 18432 17047 t (by decide),
    Function.iterate_succ_apply, sm 18432 17047 55296 51140 t (by decide),
    Function.iterate_succ_apply, sd 55296 51140 27648 25570 t (by decide),
    Function.iterate_succ_apply, sd 27648 25570 13824 12785 t (by decide),
    Function.iterate_succ_apply, sm 13824 12785 41472 38354 t (by decide),
    Function.iterate_succ_apply, sd 41472 38354 20736 19177 t (by decide),
    Function.iterate_succ_apply, sm 20736 19177 62208 57530 t (by decide),
    Function.iterate_succ_apply, sd 62208 57530 31104 28765 t (by decide),
    Function.iterate_succ_apply, sm 31104 28765 93312 86294 t (by decide),
    Function.iterate_succ_apply, sd 93312 86294 46656 43147 t (by decide),
    Function.iterate_succ_apply, sm 46656 43147 139968 129440 t (by decide),
    Function.iterate_succ_apply, sd 139968 129440 69984 64720 t (by decide),
    Function.iterate_succ_apply, sd 69984 64720 34992 32360 t (by decide),
    Function.iterate_succ_apply, sd 34992 32360 17496 16180 t (by decide),
    Function.iterate_succ_apply, sd 17496 16180 8748 8090 t (by decide),
    Function.iterate_succ_apply, sd 8748 8090 4374 4045 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7609 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7609) < 8192 * t + 7609 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7609 24576 22826 t (by decide),
    Function.iterate_succ_apply, sd 24576 22826 12288 11413 t (by decide),
    Function.iterate_succ_apply, sm 12288 11413 36864 34238 t (by decide),
    Function.iterate_succ_apply, sd 36864 34238 18432 17119 t (by decide),
    Function.iterate_succ_apply, sm 18432 17119 55296 51356 t (by decide),
    Function.iterate_succ_apply, sd 55296 51356 27648 25678 t (by decide),
    Function.iterate_succ_apply, sd 27648 25678 13824 12839 t (by decide),
    Function.iterate_succ_apply, sm 13824 12839 41472 38516 t (by decide),
    Function.iterate_succ_apply, sd 41472 38516 20736 19258 t (by decide),
    Function.iterate_succ_apply, sd 20736 19258 10368 9629 t (by decide),
    Function.iterate_succ_apply, sm 10368 9629 31104 28886 t (by decide),
    Function.iterate_succ_apply, sd 31104 28886 15552 14443 t (by decide),
    Function.iterate_succ_apply, sm 15552 14443 46656 43328 t (by decide),
    Function.iterate_succ_apply, sd 46656 43328 23328 21664 t (by decide),
    Function.iterate_succ_apply, sd 23328 21664 11664 10832 t (by decide),
    Function.iterate_succ_apply, sd 11664 10832 5832 5416 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7809 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7809) < 8192 * t + 7809 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7809 24576 23426 t (by decide),
    Function.iterate_succ_apply, sd 24576 23426 12288 11713 t (by decide),
    Function.iterate_succ_apply, sm 12288 11713 36864 35138 t (by decide),
    Function.iterate_succ_apply, sd 36864 35138 18432 17569 t (by decide),
    Function.iterate_succ_apply, sm 18432 17569 55296 52706 t (by decide),
    Function.iterate_succ_apply, sd 55296 52706 27648 26353 t (by decide),
    Function.iterate_succ_apply, sm 27648 26353 82944 79058 t (by decide),
    Function.iterate_succ_apply, sd 82944 79058 41472 39529 t (by decide),
    Function.iterate_succ_apply, sm 41472 39529 124416 118586 t (by decide),
    Function.iterate_succ_apply, sd 124416 118586 62208 59293 t (by decide),
    Function.iterate_succ_apply, sm 62208 59293 186624 177878 t (by decide),
    Function.iterate_succ_apply, sd 186624 177878 93312 88939 t (by decide),
    Function.iterate_succ_apply, sm 93312 88939 279936 266816 t (by decide),
    Function.iterate_succ_apply, sd 279936 266816 139968 133408 t (by decide),
    Function.iterate_succ_apply, sd 139968 133408 69984 66704 t (by decide),
    Function.iterate_succ_apply, sd 69984 66704 34992 33352 t (by decide),
    Function.iterate_succ_apply, sd 34992 33352 17496 16676 t (by decide),
    Function.iterate_succ_apply, sd 17496 16676 8748 8338 t (by decide),
    Function.iterate_succ_apply, sd 8748 8338 4374 4169 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7825 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7825) < 8192 * t + 7825 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7825 24576 23474 t (by decide),
    Function.iterate_succ_apply, sd 24576 23474 12288 11737 t (by decide),
    Function.iterate_succ_apply, sm 12288 11737 36864 35210 t (by decide),
    Function.iterate_succ_apply, sd 36864 35210 18432 17605 t (by decide),
    Function.iterate_succ_apply, sm 18432 17605 55296 52814 t (by decide),
    Function.iterate_succ_apply, sd 55296 52814 27648 26407 t (by decide),
    Function.iterate_succ_apply, sm 27648 26407 82944 79220 t (by decide),
    Function.iterate_succ_apply, sd 82944 79220 41472 39610 t (by decide),
    Function.iterate_succ_apply, sd 41472 39610 20736 19805 t (by decide),
    Function.iterate_succ_apply, sm 20736 19805 62208 59414 t (by decide),
    Function.iterate_succ_apply, sd 62208 59414 31104 29707 t (by decide),
    Function.iterate_succ_apply, sm 31104 29707 93312 89120 t (by decide),
    Function.iterate_succ_apply, sd 93312 89120 46656 44560 t (by decide),
    Function.iterate_succ_apply, sd 46656 44560 23328 22280 t (by decide),
    Function.iterate_succ_apply, sd 23328 22280 11664 11140 t (by decide),
    Function.iterate_succ_apply, sd 11664 11140 5832 5570 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7845 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7845) < 8192 * t + 7845 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7845 24576 23534 t (by decide),
    Function.iterate_succ_apply, sd 24576 23534 12288 11767 t (by decide),
    Function.iterate_succ_apply, sm 12288 11767 36864 35300 t (by decide),
    Function.iterate_succ_apply, sd 36864 35300 18432 17650 t (by decide),
    Function.iterate_succ_apply, sd 18432 17650 9216 8825 t (by decide),
    Function.iterate_succ_apply, sm 9216 8825 27648 26474 t (by decide),
    Function.iterate_succ_apply, sd 27648 26474 13824 13237 t (by decide),
    Function.iterate_succ_apply, sm 13824 13237 41472 39710 t (by decide),
    Function.iterate_succ_apply, sd 41472 39710 20736 19855 t (by decide),
    Function.iterate_succ_apply, sm 20736 19855 62208 59564 t (by decide),
    Function.iterate_succ_apply, sd 62208 59564 31104 29782 t (by decide),
    Function.iterate_succ_apply, sd 31104 29782 15552 14891 t (by decide),
    Function.iterate_succ_apply, sm 15552 14891 46656 44672 t (by decide),
    Function.iterate_succ_apply, sd 46656 44672 23328 22336 t (by decide),
    Function.iterate_succ_apply, sd 23328 22336 11664 11168 t (by decide),
    Function.iterate_succ_apply, sd 11664 11168 5832 5584 t (by decide), Function.iterate_zero_apply]
  omega

end OMA.Q1A081169

theorem OMA.solution : OMA.R_oeis_a081169_R1_H3_R1.H1 := by
  intro y _ _ _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show y = 8192 * (y / 8192) + 145 by omega]; exact OMA.Q1A081169.d145 _
  · rw [show y = 8192 * (y / 8192) + 185 by omega]; exact OMA.Q1A081169.d185 _
  · rw [show y = 8192 * (y / 8192) + 401 by omega]; exact OMA.Q1A081169.d401 _
  · rw [show y = 8192 * (y / 8192) + 421 by omega]; exact OMA.Q1A081169.d421 _
  · rw [show y = 8192 * (y / 8192) + 441 by omega]; exact OMA.Q1A081169.d441 _
  · rw [show y = 8192 * (y / 8192) + 657 by omega]; exact OMA.Q1A081169.d657 _
  · rw [show y = 8192 * (y / 8192) + 677 by omega]; exact OMA.Q1A081169.d677 _
  · rw [show y = 8192 * (y / 8192) + 697 by omega]; exact OMA.Q1A081169.d697 _
  · rw [show y = 8192 * (y / 8192) + 933 by omega]; exact OMA.Q1A081169.d933 _
  · rw [show y = 8192 * (y / 8192) + 953 by omega]; exact OMA.Q1A081169.d953 _
  · rw [show y = 8192 * (y / 8192) + 1169 by omega]; exact OMA.Q1A081169.d1169 _
  · rw [show y = 8192 * (y / 8192) + 1189 by omega]; exact OMA.Q1A081169.d1189 _
  · rw [show y = 8192 * (y / 8192) + 1209 by omega]; exact OMA.Q1A081169.d1209 _
  · rw [show y = 8192 * (y / 8192) + 1445 by omega]; exact OMA.Q1A081169.d1445 _
  · rw [show y = 8192 * (y / 8192) + 1465 by omega]; exact OMA.Q1A081169.d1465 _
  · rw [show y = 8192 * (y / 8192) + 1681 by omega]; exact OMA.Q1A081169.d1681 _
  · rw [show y = 8192 * (y / 8192) + 1701 by omega]; exact OMA.Q1A081169.d1701 _
  · rw [show y = 8192 * (y / 8192) + 1977 by omega]; exact OMA.Q1A081169.d1977 _
  · rw [show y = 8192 * (y / 8192) + 2213 by omega]; exact OMA.Q1A081169.d2213 _
  · rw [show y = 8192 * (y / 8192) + 2233 by omega]; exact OMA.Q1A081169.d2233 _
  · rw [show y = 8192 * (y / 8192) + 2449 by omega]; exact OMA.Q1A081169.d2449 _
  · rw [show y = 8192 * (y / 8192) + 2469 by omega]; exact OMA.Q1A081169.d2469 _
  · rw [show y = 8192 * (y / 8192) + 2489 by omega]; exact OMA.Q1A081169.d2489 _
  · rw [show y = 8192 * (y / 8192) + 2705 by omega]; exact OMA.Q1A081169.d2705 _
  · rw [show y = 8192 * (y / 8192) + 2725 by omega]; exact OMA.Q1A081169.d2725 _
  · rw [show y = 8192 * (y / 8192) + 3001 by omega]; exact OMA.Q1A081169.d3001 _
  · rw [show y = 8192 * (y / 8192) + 3217 by omega]; exact OMA.Q1A081169.d3217 _
  · rw [show y = 8192 * (y / 8192) + 3237 by omega]; exact OMA.Q1A081169.d3237 _
  · rw [show y = 8192 * (y / 8192) + 3481 by omega]; exact OMA.Q1A081169.d3481 _
  · rw [show y = 8192 * (y / 8192) + 3513 by omega]; exact OMA.Q1A081169.d3513 _
  · rw [show y = 8192 * (y / 8192) + 3713 by omega]; exact OMA.Q1A081169.d3713 _
  · rw [show y = 8192 * (y / 8192) + 3729 by omega]; exact OMA.Q1A081169.d3729 _
  · rw [show y = 8192 * (y / 8192) + 3737 by omega]; exact OMA.Q1A081169.d3737 _
  · rw [show y = 8192 * (y / 8192) + 3749 by omega]; exact OMA.Q1A081169.d3749 _
  · rw [show y = 8192 * (y / 8192) + 3969 by omega]; exact OMA.Q1A081169.d3969 _
  · rw [show y = 8192 * (y / 8192) + 3993 by omega]; exact OMA.Q1A081169.d3993 _
  · rw [show y = 8192 * (y / 8192) + 4225 by omega]; exact OMA.Q1A081169.d4225 _
  · rw [show y = 8192 * (y / 8192) + 4281 by omega]; exact OMA.Q1A081169.d4281 _
  · rw [show y = 8192 * (y / 8192) + 4505 by omega]; exact OMA.Q1A081169.d4505 _
  · rw [show y = 8192 * (y / 8192) + 4517 by omega]; exact OMA.Q1A081169.d4517 _
  · rw [show y = 8192 * (y / 8192) + 4537 by omega]; exact OMA.Q1A081169.d4537 _
  · rw [show y = 8192 * (y / 8192) + 4737 by omega]; exact OMA.Q1A081169.d4737 _
  · rw [show y = 8192 * (y / 8192) + 4753 by omega]; exact OMA.Q1A081169.d4753 _
  · rw [show y = 8192 * (y / 8192) + 4773 by omega]; exact OMA.Q1A081169.d4773 _
  · rw [show y = 8192 * (y / 8192) + 5049 by omega]; exact OMA.Q1A081169.d5049 _
  · rw [show y = 8192 * (y / 8192) + 5285 by omega]; exact OMA.Q1A081169.d5285 _
  · rw [show y = 8192 * (y / 8192) + 5529 by omega]; exact OMA.Q1A081169.d5529 _
  · rw [show y = 8192 * (y / 8192) + 5561 by omega]; exact OMA.Q1A081169.d5561 _
  · rw [show y = 8192 * (y / 8192) + 5761 by omega]; exact OMA.Q1A081169.d5761 _
  · rw [show y = 8192 * (y / 8192) + 5777 by omega]; exact OMA.Q1A081169.d5777 _
  · rw [show y = 8192 * (y / 8192) + 5797 by omega]; exact OMA.Q1A081169.d5797 _
  · rw [show y = 8192 * (y / 8192) + 6545 by omega]; exact OMA.Q1A081169.d6545 _
  · rw [show y = 8192 * (y / 8192) + 6585 by omega]; exact OMA.Q1A081169.d6585 _
  · rw [show y = 8192 * (y / 8192) + 6801 by omega]; exact OMA.Q1A081169.d6801 _
  · rw [show y = 8192 * (y / 8192) + 6821 by omega]; exact OMA.Q1A081169.d6821 _
  · rw [show y = 8192 * (y / 8192) + 7057 by omega]; exact OMA.Q1A081169.d7057 _
  · rw [show y = 8192 * (y / 8192) + 7313 by omega]; exact OMA.Q1A081169.d7313 _
  · rw [show y = 8192 * (y / 8192) + 7569 by omega]; exact OMA.Q1A081169.d7569 _
  · rw [show y = 8192 * (y / 8192) + 7577 by omega]; exact OMA.Q1A081169.d7577 _
  · rw [show y = 8192 * (y / 8192) + 7609 by omega]; exact OMA.Q1A081169.d7609 _
  · rw [show y = 8192 * (y / 8192) + 7809 by omega]; exact OMA.Q1A081169.d7809 _
  · rw [show y = 8192 * (y / 8192) + 7825 by omega]; exact OMA.Q1A081169.d7825 _
  · rw [show y = 8192 * (y / 8192) + 7845 by omega]; exact OMA.Q1A081169.d7845 _
