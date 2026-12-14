import OMAReductions.R_oeis_a081169_R1_H1_R1

-- Step oeis-a081169.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a081169.R1.H1.R1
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

lemma d25 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 25) < 8192 * t + 25 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 25 24576 74 t (by decide),
    Function.iterate_succ_apply, sd 24576 74 12288 37 t (by decide),
    Function.iterate_succ_apply, sm 12288 37 36864 110 t (by decide),
    Function.iterate_succ_apply, sd 36864 110 18432 55 t (by decide),
    Function.iterate_succ_apply, sm 18432 55 55296 164 t (by decide),
    Function.iterate_succ_apply, sd 55296 164 27648 82 t (by decide),
    Function.iterate_succ_apply, sd 27648 82 13824 41 t (by decide),
    Function.iterate_succ_apply, sm 13824 41 41472 122 t (by decide),
    Function.iterate_succ_apply, sd 41472 122 20736 61 t (by decide),
    Function.iterate_succ_apply, sm 20736 61 62208 182 t (by decide),
    Function.iterate_succ_apply, sd 62208 182 31104 91 t (by decide),
    Function.iterate_succ_apply, sm 31104 91 93312 272 t (by decide),
    Function.iterate_succ_apply, sd 93312 272 46656 136 t (by decide),
    Function.iterate_succ_apply, sd 46656 136 23328 68 t (by decide),
    Function.iterate_succ_apply, sd 23328 68 11664 34 t (by decide),
    Function.iterate_succ_apply, sd 11664 34 5832 17 t (by decide), Function.iterate_zero_apply]
  omega

lemma d33 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 33) < 8192 * t + 33 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 33 24576 98 t (by decide),
    Function.iterate_succ_apply, sd 24576 98 12288 49 t (by decide),
    Function.iterate_succ_apply, sm 12288 49 36864 146 t (by decide),
    Function.iterate_succ_apply, sd 36864 146 18432 73 t (by decide),
    Function.iterate_succ_apply, sm 18432 73 55296 218 t (by decide),
    Function.iterate_succ_apply, sd 55296 218 27648 109 t (by decide),
    Function.iterate_succ_apply, sm 27648 109 82944 326 t (by decide),
    Function.iterate_succ_apply, sd 82944 326 41472 163 t (by decide),
    Function.iterate_succ_apply, sm 41472 163 124416 488 t (by decide),
    Function.iterate_succ_apply, sd 124416 488 62208 244 t (by decide),
    Function.iterate_succ_apply, sd 62208 244 31104 122 t (by decide),
    Function.iterate_succ_apply, sd 31104 122 15552 61 t (by decide),
    Function.iterate_succ_apply, sm 15552 61 46656 182 t (by decide),
    Function.iterate_succ_apply, sd 46656 182 23328 91 t (by decide),
    Function.iterate_succ_apply, sm 23328 91 69984 272 t (by decide),
    Function.iterate_succ_apply, sd 69984 272 34992 136 t (by decide),
    Function.iterate_succ_apply, sd 34992 136 17496 68 t (by decide),
    Function.iterate_succ_apply, sd 17496 68 8748 34 t (by decide),
    Function.iterate_succ_apply, sd 8748 34 4374 17 t (by decide), Function.iterate_zero_apply]
  omega

lemma d281 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 281) < 8192 * t + 281 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 281 24576 842 t (by decide),
    Function.iterate_succ_apply, sd 24576 842 12288 421 t (by decide),
    Function.iterate_succ_apply, sm 12288 421 36864 1262 t (by decide),
    Function.iterate_succ_apply, sd 36864 1262 18432 631 t (by decide),
    Function.iterate_succ_apply, sm 18432 631 55296 1892 t (by decide),
    Function.iterate_succ_apply, sd 55296 1892 27648 946 t (by decide),
    Function.iterate_succ_apply, sd 27648 946 13824 473 t (by decide),
    Function.iterate_succ_apply, sm 13824 473 41472 1418 t (by decide),
    Function.iterate_succ_apply, sd 41472 1418 20736 709 t (by decide),
    Function.iterate_succ_apply, sm 20736 709 62208 2126 t (by decide),
    Function.iterate_succ_apply, sd 62208 2126 31104 1063 t (by decide),
    Function.iterate_succ_apply, sm 31104 1063 93312 3188 t (by decide),
    Function.iterate_succ_apply, sd 93312 3188 46656 1594 t (by decide),
    Function.iterate_succ_apply, sd 46656 1594 23328 797 t (by decide),
    Function.iterate_succ_apply, sm 23328 797 69984 2390 t (by decide),
    Function.iterate_succ_apply, sd 69984 2390 34992 1195 t (by decide),
    Function.iterate_succ_apply, sm 34992 1195 104976 3584 t (by decide),
    Function.iterate_succ_apply, sd 104976 3584 52488 1792 t (by decide),
    Function.iterate_succ_apply, sd 52488 1792 26244 896 t (by decide),
    Function.iterate_succ_apply, sd 26244 896 13122 448 t (by decide),
    Function.iterate_succ_apply, sd 13122 448 6561 224 t (by decide), Function.iterate_zero_apply]
  omega

lemma d289 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 289) < 8192 * t + 289 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 289 24576 866 t (by decide),
    Function.iterate_succ_apply, sd 24576 866 12288 433 t (by decide),
    Function.iterate_succ_apply, sm 12288 433 36864 1298 t (by decide),
    Function.iterate_succ_apply, sd 36864 1298 18432 649 t (by decide),
    Function.iterate_succ_apply, sm 18432 649 55296 1946 t (by decide),
    Function.iterate_succ_apply, sd 55296 1946 27648 973 t (by decide),
    Function.iterate_succ_apply, sm 27648 973 82944 2918 t (by decide),
    Function.iterate_succ_apply, sd 82944 2918 41472 1459 t (by decide),
    Function.iterate_succ_apply, sm 41472 1459 124416 4376 t (by decide),
    Function.iterate_succ_apply, sd 124416 4376 62208 2188 t (by decide),
    Function.iterate_succ_apply, sd 62208 2188 31104 1094 t (by decide),
    Function.iterate_succ_apply, sd 31104 1094 15552 547 t (by decide),
    Function.iterate_succ_apply, sm 15552 547 46656 1640 t (by decide),
    Function.iterate_succ_apply, sd 46656 1640 23328 820 t (by decide),
    Function.iterate_succ_apply, sd 23328 820 11664 410 t (by decide),
    Function.iterate_succ_apply, sd 11664 410 5832 205 t (by decide), Function.iterate_zero_apply]
  omega

lemma d517 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 517) < 8192 * t + 517 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 517 24576 1550 t (by decide),
    Function.iterate_succ_apply, sd 24576 1550 12288 775 t (by decide),
    Function.iterate_succ_apply, sm 12288 775 36864 2324 t (by decide),
    Function.iterate_succ_apply, sd 36864 2324 18432 1162 t (by decide),
    Function.iterate_succ_apply, sd 18432 1162 9216 581 t (by decide),
    Function.iterate_succ_apply, sm 9216 581 27648 1742 t (by decide),
    Function.iterate_succ_apply, sd 27648 1742 13824 871 t (by decide),
    Function.iterate_succ_apply, sm 13824 871 41472 2612 t (by decide),
    Function.iterate_succ_apply, sd 41472 2612 20736 1306 t (by decide),
    Function.iterate_succ_apply, sd 20736 1306 10368 653 t (by decide),
    Function.iterate_succ_apply, sm 10368 653 31104 1958 t (by decide),
    Function.iterate_succ_apply, sd 31104 1958 15552 979 t (by decide),
    Function.iterate_succ_apply, sm 15552 979 46656 2936 t (by decide),
    Function.iterate_succ_apply, sd 46656 2936 23328 1468 t (by decide),
    Function.iterate_succ_apply, sd 23328 1468 11664 734 t (by decide),
    Function.iterate_succ_apply, sd 11664 734 5832 367 t (by decide), Function.iterate_zero_apply]
  omega

lemma d537 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 537) < 8192 * t + 537 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 537 24576 1610 t (by decide),
    Function.iterate_succ_apply, sd 24576 1610 12288 805 t (by decide),
    Function.iterate_succ_apply, sm 12288 805 36864 2414 t (by decide),
    Function.iterate_succ_apply, sd 36864 2414 18432 1207 t (by decide),
    Function.iterate_succ_apply, sm 18432 1207 55296 3620 t (by decide),
    Function.iterate_succ_apply, sd 55296 3620 27648 1810 t (by decide),
    Function.iterate_succ_apply, sd 27648 1810 13824 905 t (by decide),
    Function.iterate_succ_apply, sm 13824 905 41472 2714 t (by decide),
    Function.iterate_succ_apply, sd 41472 2714 20736 1357 t (by decide),
    Function.iterate_succ_apply, sm 20736 1357 62208 4070 t (by decide),
    Function.iterate_succ_apply, sd 62208 4070 31104 2035 t (by decide),
    Function.iterate_succ_apply, sm 31104 2035 93312 6104 t (by decide),
    Function.iterate_succ_apply, sd 93312 6104 46656 3052 t (by decide),
    Function.iterate_succ_apply, sd 46656 3052 23328 1526 t (by decide),
    Function.iterate_succ_apply, sd 23328 1526 11664 763 t (by decide),
    Function.iterate_succ_apply, sm 11664 763 34992 2288 t (by decide),
    Function.iterate_succ_apply, sd 34992 2288 17496 1144 t (by decide),
    Function.iterate_succ_apply, sd 17496 1144 8748 572 t (by decide),
    Function.iterate_succ_apply, sd 8748 572 4374 286 t (by decide), Function.iterate_zero_apply]
  omega

lemma d793 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 793) < 8192 * t + 793 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 793 24576 2378 t (by decide),
    Function.iterate_succ_apply, sd 24576 2378 12288 1189 t (by decide),
    Function.iterate_succ_apply, sm 12288 1189 36864 3566 t (by decide),
    Function.iterate_succ_apply, sd 36864 3566 18432 1783 t (by decide),
    Function.iterate_succ_apply, sm 18432 1783 55296 5348 t (by decide),
    Function.iterate_succ_apply, sd 55296 5348 27648 2674 t (by decide),
    Function.iterate_succ_apply, sd 27648 2674 13824 1337 t (by decide),
    Function.iterate_succ_apply, sm 13824 1337 41472 4010 t (by decide),
    Function.iterate_succ_apply, sd 41472 4010 20736 2005 t (by decide),
    Function.iterate_succ_apply, sm 20736 2005 62208 6014 t (by decide),
    Function.iterate_succ_apply, sd 62208 6014 31104 3007 t (by decide),
    Function.iterate_succ_apply, sm 31104 3007 93312 9020 t (by decide),
    Function.iterate_succ_apply, sd 93312 9020 46656 4510 t (by decide),
    Function.iterate_succ_apply, sd 46656 4510 23328 2255 t (by decide),
    Function.iterate_succ_apply, sm 23328 2255 69984 6764 t (by decide),
    Function.iterate_succ_apply, sd 69984 6764 34992 3382 t (by decide),
    Function.iterate_succ_apply, sd 34992 3382 17496 1691 t (by decide),
    Function.iterate_succ_apply, sm 17496 1691 52488 5072 t (by decide),
    Function.iterate_succ_apply, sd 52488 5072 26244 2536 t (by decide),
    Function.iterate_succ_apply, sd 26244 2536 13122 1268 t (by decide),
    Function.iterate_succ_apply, sd 13122 1268 6561 634 t (by decide), Function.iterate_zero_apply]
  omega

lemma d801 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 801) < 8192 * t + 801 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 801 24576 2402 t (by decide),
    Function.iterate_succ_apply, sd 24576 2402 12288 1201 t (by decide),
    Function.iterate_succ_apply, sm 12288 1201 36864 3602 t (by decide),
    Function.iterate_succ_apply, sd 36864 3602 18432 1801 t (by decide),
    Function.iterate_succ_apply, sm 18432 1801 55296 5402 t (by decide),
    Function.iterate_succ_apply, sd 55296 5402 27648 2701 t (by decide),
    Function.iterate_succ_apply, sm 27648 2701 82944 8102 t (by decide),
    Function.iterate_succ_apply, sd 82944 8102 41472 4051 t (by decide),
    Function.iterate_succ_apply, sm 41472 4051 124416 12152 t (by decide),
    Function.iterate_succ_apply, sd 124416 12152 62208 6076 t (by decide),
    Function.iterate_succ_apply, sd 62208 6076 31104 3038 t (by decide),
    Function.iterate_succ_apply, sd 31104 3038 15552 1519 t (by decide),
    Function.iterate_succ_apply, sm 15552 1519 46656 4556 t (by decide),
    Function.iterate_succ_apply, sd 46656 4556 23328 2278 t (by decide),
    Function.iterate_succ_apply, sd 23328 2278 11664 1139 t (by decide),
    Function.iterate_succ_apply, sm 11664 1139 34992 3416 t (by decide),
    Function.iterate_succ_apply, sd 34992 3416 17496 1708 t (by decide),
    Function.iterate_succ_apply, sd 17496 1708 8748 854 t (by decide),
    Function.iterate_succ_apply, sd 8748 854 4374 427 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1049 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1049) < 8192 * t + 1049 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1049 24576 3146 t (by decide),
    Function.iterate_succ_apply, sd 24576 3146 12288 1573 t (by decide),
    Function.iterate_succ_apply, sm 12288 1573 36864 4718 t (by decide),
    Function.iterate_succ_apply, sd 36864 4718 18432 2359 t (by decide),
    Function.iterate_succ_apply, sm 18432 2359 55296 7076 t (by decide),
    Function.iterate_succ_apply, sd 55296 7076 27648 3538 t (by decide),
    Function.iterate_succ_apply, sd 27648 3538 13824 1769 t (by decide),
    Function.iterate_succ_apply, sm 13824 1769 41472 5306 t (by decide),
    Function.iterate_succ_apply, sd 41472 5306 20736 2653 t (by decide),
    Function.iterate_succ_apply, sm 20736 2653 62208 7958 t (by decide),
    Function.iterate_succ_apply, sd 62208 7958 31104 3979 t (by decide),
    Function.iterate_succ_apply, sm 31104 3979 93312 11936 t (by decide),
    Function.iterate_succ_apply, sd 93312 11936 46656 5968 t (by decide),
    Function.iterate_succ_apply, sd 46656 5968 23328 2984 t (by decide),
    Function.iterate_succ_apply, sd 23328 2984 11664 1492 t (by decide),
    Function.iterate_succ_apply, sd 11664 1492 5832 746 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1313 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1313) < 8192 * t + 1313 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1313 24576 3938 t (by decide),
    Function.iterate_succ_apply, sd 24576 3938 12288 1969 t (by decide),
    Function.iterate_succ_apply, sm 12288 1969 36864 5906 t (by decide),
    Function.iterate_succ_apply, sd 36864 5906 18432 2953 t (by decide),
    Function.iterate_succ_apply, sm 18432 2953 55296 8858 t (by decide),
    Function.iterate_succ_apply, sd 55296 8858 27648 4429 t (by decide),
    Function.iterate_succ_apply, sm 27648 4429 82944 13286 t (by decide),
    Function.iterate_succ_apply, sd 82944 13286 41472 6643 t (by decide),
    Function.iterate_succ_apply, sm 41472 6643 124416 19928 t (by decide),
    Function.iterate_succ_apply, sd 124416 19928 62208 9964 t (by decide),
    Function.iterate_succ_apply, sd 62208 9964 31104 4982 t (by decide),
    Function.iterate_succ_apply, sd 31104 4982 15552 2491 t (by decide),
    Function.iterate_succ_apply, sm 15552 2491 46656 7472 t (by decide),
    Function.iterate_succ_apply, sd 46656 7472 23328 3736 t (by decide),
    Function.iterate_succ_apply, sd 23328 3736 11664 1868 t (by decide),
    Function.iterate_succ_apply, sd 11664 1868 5832 934 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1541 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1541) < 8192 * t + 1541 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1541 24576 4622 t (by decide),
    Function.iterate_succ_apply, sd 24576 4622 12288 2311 t (by decide),
    Function.iterate_succ_apply, sm 12288 2311 36864 6932 t (by decide),
    Function.iterate_succ_apply, sd 36864 6932 18432 3466 t (by decide),
    Function.iterate_succ_apply, sd 18432 3466 9216 1733 t (by decide),
    Function.iterate_succ_apply, sm 9216 1733 27648 5198 t (by decide),
    Function.iterate_succ_apply, sd 27648 5198 13824 2599 t (by decide),
    Function.iterate_succ_apply, sm 13824 2599 41472 7796 t (by decide),
    Function.iterate_succ_apply, sd 41472 7796 20736 3898 t (by decide),
    Function.iterate_succ_apply, sd 20736 3898 10368 1949 t (by decide),
    Function.iterate_succ_apply, sm 10368 1949 31104 5846 t (by decide),
    Function.iterate_succ_apply, sd 31104 5846 15552 2923 t (by decide),
    Function.iterate_succ_apply, sm 15552 2923 46656 8768 t (by decide),
    Function.iterate_succ_apply, sd 46656 8768 23328 4384 t (by decide),
    Function.iterate_succ_apply, sd 23328 4384 11664 2192 t (by decide),
    Function.iterate_succ_apply, sd 11664 2192 5832 1096 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1561 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1561) < 8192 * t + 1561 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1561 24576 4682 t (by decide),
    Function.iterate_succ_apply, sd 24576 4682 12288 2341 t (by decide),
    Function.iterate_succ_apply, sm 12288 2341 36864 7022 t (by decide),
    Function.iterate_succ_apply, sd 36864 7022 18432 3511 t (by decide),
    Function.iterate_succ_apply, sm 18432 3511 55296 10532 t (by decide),
    Function.iterate_succ_apply, sd 55296 10532 27648 5266 t (by decide),
    Function.iterate_succ_apply, sd 27648 5266 13824 2633 t (by decide),
    Function.iterate_succ_apply, sm 13824 2633 41472 7898 t (by decide),
    Function.iterate_succ_apply, sd 41472 7898 20736 3949 t (by decide),
    Function.iterate_succ_apply, sm 20736 3949 62208 11846 t (by decide),
    Function.iterate_succ_apply, sd 62208 11846 31104 5923 t (by decide),
    Function.iterate_succ_apply, sm 31104 5923 93312 17768 t (by decide),
    Function.iterate_succ_apply, sd 93312 17768 46656 8884 t (by decide),
    Function.iterate_succ_apply, sd 46656 8884 23328 4442 t (by decide),
    Function.iterate_succ_apply, sd 23328 4442 11664 2221 t (by decide),
    Function.iterate_succ_apply, sm 11664 2221 34992 6662 t (by decide),
    Function.iterate_succ_apply, sd 34992 6662 17496 3331 t (by decide),
    Function.iterate_succ_apply, sm 17496 3331 52488 9992 t (by decide),
    Function.iterate_succ_apply, sd 52488 9992 26244 4996 t (by decide),
    Function.iterate_succ_apply, sd 26244 4996 13122 2498 t (by decide),
    Function.iterate_succ_apply, sd 13122 2498 6561 1249 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1817 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1817) < 8192 * t + 1817 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1817 24576 5450 t (by decide),
    Function.iterate_succ_apply, sd 24576 5450 12288 2725 t (by decide),
    Function.iterate_succ_apply, sm 12288 2725 36864 8174 t (by decide),
    Function.iterate_succ_apply, sd 36864 8174 18432 4087 t (by decide),
    Function.iterate_succ_apply, sm 18432 4087 55296 12260 t (by decide),
    Function.iterate_succ_apply, sd 55296 12260 27648 6130 t (by decide),
    Function.iterate_succ_apply, sd 27648 6130 13824 3065 t (by decide),
    Function.iterate_succ_apply, sm 13824 3065 41472 9194 t (by decide),
    Function.iterate_succ_apply, sd 41472 9194 20736 4597 t (by decide),
    Function.iterate_succ_apply, sm 20736 4597 62208 13790 t (by decide),
    Function.iterate_succ_apply, sd 62208 13790 31104 6895 t (by decide),
    Function.iterate_succ_apply, sm 31104 6895 93312 20684 t (by decide),
    Function.iterate_succ_apply, sd 93312 20684 46656 10342 t (by decide),
    Function.iterate_succ_apply, sd 46656 10342 23328 5171 t (by decide),
    Function.iterate_succ_apply, sm 23328 5171 69984 15512 t (by decide),
    Function.iterate_succ_apply, sd 69984 15512 34992 7756 t (by decide),
    Function.iterate_succ_apply, sd 34992 7756 17496 3878 t (by decide),
    Function.iterate_succ_apply, sd 17496 3878 8748 1939 t (by decide),
    Function.iterate_succ_apply, sm 8748 1939 26244 5816 t (by decide),
    Function.iterate_succ_apply, sd 26244 5816 13122 2908 t (by decide),
    Function.iterate_succ_apply, sd 13122 2908 6561 1454 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2065 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2065) < 8192 * t + 2065 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2065 24576 6194 t (by decide),
    Function.iterate_succ_apply, sd 24576 6194 12288 3097 t (by decide),
    Function.iterate_succ_apply, sm 12288 3097 36864 9290 t (by decide),
    Function.iterate_succ_apply, sd 36864 9290 18432 4645 t (by decide),
    Function.iterate_succ_apply, sm 18432 4645 55296 13934 t (by decide),
    Function.iterate_succ_apply, sd 55296 13934 27648 6967 t (by decide),
    Function.iterate_succ_apply, sm 27648 6967 82944 20900 t (by decide),
    Function.iterate_succ_apply, sd 82944 20900 41472 10450 t (by decide),
    Function.iterate_succ_apply, sd 41472 10450 20736 5225 t (by decide),
    Function.iterate_succ_apply, sm 20736 5225 62208 15674 t (by decide),
    Function.iterate_succ_apply, sd 62208 15674 31104 7837 t (by decide),
    Function.iterate_succ_apply, sm 31104 7837 93312 23510 t (by decide),
    Function.iterate_succ_apply, sd 93312 23510 46656 11755 t (by decide),
    Function.iterate_succ_apply, sm 46656 11755 139968 35264 t (by decide),
    Function.iterate_succ_apply, sd 139968 35264 69984 17632 t (by decide),
    Function.iterate_succ_apply, sd 69984 17632 34992 8816 t (by decide),
    Function.iterate_succ_apply, sd 34992 8816 17496 4408 t (by decide),
    Function.iterate_succ_apply, sd 17496 4408 8748 2204 t (by decide),
    Function.iterate_succ_apply, sd 8748 2204 4374 1102 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2073 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2073) < 8192 * t + 2073 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2073 24576 6218 t (by decide),
    Function.iterate_succ_apply, sd 24576 6218 12288 3109 t (by decide),
    Function.iterate_succ_apply, sm 12288 3109 36864 9326 t (by decide),
    Function.iterate_succ_apply, sd 36864 9326 18432 4663 t (by decide),
    Function.iterate_succ_apply, sm 18432 4663 55296 13988 t (by decide),
    Function.iterate_succ_apply, sd 55296 13988 27648 6994 t (by decide),
    Function.iterate_succ_apply, sd 27648 6994 13824 3497 t (by decide),
    Function.iterate_succ_apply, sm 13824 3497 41472 10490 t (by decide),
    Function.iterate_succ_apply, sd 41472 10490 20736 5245 t (by decide),
    Function.iterate_succ_apply, sm 20736 5245 62208 15734 t (by decide),
    Function.iterate_succ_apply, sd 62208 15734 31104 7867 t (by decide),
    Function.iterate_succ_apply, sm 31104 7867 93312 23600 t (by decide),
    Function.iterate_succ_apply, sd 93312 23600 46656 11800 t (by decide),
    Function.iterate_succ_apply, sd 46656 11800 23328 5900 t (by decide),
    Function.iterate_succ_apply, sd 23328 5900 11664 2950 t (by decide),
    Function.iterate_succ_apply, sd 11664 2950 5832 1475 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2309 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2309) < 8192 * t + 2309 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2309 24576 6926 t (by decide),
    Function.iterate_succ_apply, sd 24576 6926 12288 3463 t (by decide),
    Function.iterate_succ_apply, sm 12288 3463 36864 10388 t (by decide),
    Function.iterate_succ_apply, sd 36864 10388 18432 5194 t (by decide),
    Function.iterate_succ_apply, sd 18432 5194 9216 2597 t (by decide),
    Function.iterate_succ_apply, sm 9216 2597 27648 7790 t (by decide),
    Function.iterate_succ_apply, sd 27648 7790 13824 3895 t (by decide),
    Function.iterate_succ_apply, sm 13824 3895 41472 11684 t (by decide),
    Function.iterate_succ_apply, sd 41472 11684 20736 5842 t (by decide),
    Function.iterate_succ_apply, sd 20736 5842 10368 2921 t (by decide),
    Function.iterate_succ_apply, sm 10368 2921 31104 8762 t (by decide),
    Function.iterate_succ_apply, sd 31104 8762 15552 4381 t (by decide),
    Function.iterate_succ_apply, sm 15552 4381 46656 13142 t (by decide),
    Function.iterate_succ_apply, sd 46656 13142 23328 6571 t (by decide),
    Function.iterate_succ_apply, sm 23328 6571 69984 19712 t (by decide),
    Function.iterate_succ_apply, sd 69984 19712 34992 9856 t (by decide),
    Function.iterate_succ_apply, sd 34992 9856 17496 4928 t (by decide),
    Function.iterate_succ_apply, sd 17496 4928 8748 2464 t (by decide),
    Function.iterate_succ_apply, sd 8748 2464 4374 1232 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2321 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2321) < 8192 * t + 2321 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2321 24576 6962 t (by decide),
    Function.iterate_succ_apply, sd 24576 6962 12288 3481 t (by decide),
    Function.iterate_succ_apply, sm 12288 3481 36864 10442 t (by decide),
    Function.iterate_succ_apply, sd 36864 10442 18432 5221 t (by decide),
    Function.iterate_succ_apply, sm 18432 5221 55296 15662 t (by decide),
    Function.iterate_succ_apply, sd 55296 15662 27648 7831 t (by decide),
    Function.iterate_succ_apply, sm 27648 7831 82944 23492 t (by decide),
    Function.iterate_succ_apply, sd 82944 23492 41472 11746 t (by decide),
    Function.iterate_succ_apply, sd 41472 11746 20736 5873 t (by decide),
    Function.iterate_succ_apply, sm 20736 5873 62208 17618 t (by decide),
    Function.iterate_succ_apply, sd 62208 17618 31104 8809 t (by decide),
    Function.iterate_succ_apply, sm 31104 8809 93312 26426 t (by decide),
    Function.iterate_succ_apply, sd 93312 26426 46656 13213 t (by decide),
    Function.iterate_succ_apply, sm 46656 13213 139968 39638 t (by decide),
    Function.iterate_succ_apply, sd 139968 39638 69984 19819 t (by decide),
    Function.iterate_succ_apply, sm 69984 19819 209952 59456 t (by decide),
    Function.iterate_succ_apply, sd 209952 59456 104976 29728 t (by decide),
    Function.iterate_succ_apply, sd 104976 29728 52488 14864 t (by decide),
    Function.iterate_succ_apply, sd 52488 14864 26244 7432 t (by decide),
    Function.iterate_succ_apply, sd 26244 7432 13122 3716 t (by decide),
    Function.iterate_succ_apply, sd 13122 3716 6561 1858 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2337 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2337) < 8192 * t + 2337 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2337 24576 7010 t (by decide),
    Function.iterate_succ_apply, sd 24576 7010 12288 3505 t (by decide),
    Function.iterate_succ_apply, sm 12288 3505 36864 10514 t (by decide),
    Function.iterate_succ_apply, sd 36864 10514 18432 5257 t (by decide),
    Function.iterate_succ_apply, sm 18432 5257 55296 15770 t (by decide),
    Function.iterate_succ_apply, sd 55296 15770 27648 7885 t (by decide),
    Function.iterate_succ_apply, sm 27648 7885 82944 23654 t (by decide),
    Function.iterate_succ_apply, sd 82944 23654 41472 11827 t (by decide),
    Function.iterate_succ_apply, sm 41472 11827 124416 35480 t (by decide),
    Function.iterate_succ_apply, sd 124416 35480 62208 17740 t (by decide),
    Function.iterate_succ_apply, sd 62208 17740 31104 8870 t (by decide),
    Function.iterate_succ_apply, sd 31104 8870 15552 4435 t (by decide),
    Function.iterate_succ_apply, sm 15552 4435 46656 13304 t (by decide),
    Function.iterate_succ_apply, sd 46656 13304 23328 6652 t (by decide),
    Function.iterate_succ_apply, sd 23328 6652 11664 3326 t (by decide),
    Function.iterate_succ_apply, sd 11664 3326 5832 1663 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2565 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2565) < 8192 * t + 2565 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2565 24576 7694 t (by decide),
    Function.iterate_succ_apply, sd 24576 7694 12288 3847 t (by decide),
    Function.iterate_succ_apply, sm 12288 3847 36864 11540 t (by decide),
    Function.iterate_succ_apply, sd 36864 11540 18432 5770 t (by decide),
    Function.iterate_succ_apply, sd 18432 5770 9216 2885 t (by decide),
    Function.iterate_succ_apply, sm 9216 2885 27648 8654 t (by decide),
    Function.iterate_succ_apply, sd 27648 8654 13824 4327 t (by decide),
    Function.iterate_succ_apply, sm 13824 4327 41472 12980 t (by decide),
    Function.iterate_succ_apply, sd 41472 12980 20736 6490 t (by decide),
    Function.iterate_succ_apply, sd 20736 6490 10368 3245 t (by decide),
    Function.iterate_succ_apply, sm 10368 3245 31104 9734 t (by decide),
    Function.iterate_succ_apply, sd 31104 9734 15552 4867 t (by decide),
    Function.iterate_succ_apply, sm 15552 4867 46656 14600 t (by decide),
    Function.iterate_succ_apply, sd 46656 14600 23328 7300 t (by decide),
    Function.iterate_succ_apply, sd 23328 7300 11664 3650 t (by decide),
    Function.iterate_succ_apply, sd 11664 3650 5832 1825 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2577 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2577) < 8192 * t + 2577 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2577 24576 7730 t (by decide),
    Function.iterate_succ_apply, sd 24576 7730 12288 3865 t (by decide),
    Function.iterate_succ_apply, sm 12288 3865 36864 11594 t (by decide),
    Function.iterate_succ_apply, sd 36864 11594 18432 5797 t (by decide),
    Function.iterate_succ_apply, sm 18432 5797 55296 17390 t (by decide),
    Function.iterate_succ_apply, sd 55296 17390 27648 8695 t (by decide),
    Function.iterate_succ_apply, sm 27648 8695 82944 26084 t (by decide),
    Function.iterate_succ_apply, sd 82944 26084 41472 13042 t (by decide),
    Function.iterate_succ_apply, sd 41472 13042 20736 6521 t (by decide),
    Function.iterate_succ_apply, sm 20736 6521 62208 19562 t (by decide),
    Function.iterate_succ_apply, sd 62208 19562 31104 9781 t (by decide),
    Function.iterate_succ_apply, sm 31104 9781 93312 29342 t (by decide),
    Function.iterate_succ_apply, sd 93312 29342 46656 14671 t (by decide),
    Function.iterate_succ_apply, sm 46656 14671 139968 44012 t (by decide),
    Function.iterate_succ_apply, sd 139968 44012 69984 22006 t (by decide),
    Function.iterate_succ_apply, sd 69984 22006 34992 11003 t (by decide),
    Function.iterate_succ_apply, sm 34992 11003 104976 33008 t (by decide),
    Function.iterate_succ_apply, sd 104976 33008 52488 16504 t (by decide),
    Function.iterate_succ_apply, sd 52488 16504 26244 8252 t (by decide),
    Function.iterate_succ_apply, sd 26244 8252 13122 4126 t (by decide),
    Function.iterate_succ_apply, sd 13122 4126 6561 2063 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2585 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2585) < 8192 * t + 2585 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2585 24576 7754 t (by decide),
    Function.iterate_succ_apply, sd 24576 7754 12288 3877 t (by decide),
    Function.iterate_succ_apply, sm 12288 3877 36864 11630 t (by decide),
    Function.iterate_succ_apply, sd 36864 11630 18432 5815 t (by decide),
    Function.iterate_succ_apply, sm 18432 5815 55296 17444 t (by decide),
    Function.iterate_succ_apply, sd 55296 17444 27648 8722 t (by decide),
    Function.iterate_succ_apply, sd 27648 8722 13824 4361 t (by decide),
    Function.iterate_succ_apply, sm 13824 4361 41472 13082 t (by decide),
    Function.iterate_succ_apply, sd 41472 13082 20736 6541 t (by decide),
    Function.iterate_succ_apply, sm 20736 6541 62208 19622 t (by decide),
    Function.iterate_succ_apply, sd 62208 19622 31104 9811 t (by decide),
    Function.iterate_succ_apply, sm 31104 9811 93312 29432 t (by decide),
    Function.iterate_succ_apply, sd 93312 29432 46656 14716 t (by decide),
    Function.iterate_succ_apply, sd 46656 14716 23328 7358 t (by decide),
    Function.iterate_succ_apply, sd 23328 7358 11664 3679 t (by decide),
    Function.iterate_succ_apply, sm 11664 3679 34992 11036 t (by decide),
    Function.iterate_succ_apply, sd 34992 11036 17496 5518 t (by decide),
    Function.iterate_succ_apply, sd 17496 5518 8748 2759 t (by decide),
    Function.iterate_succ_apply, sm 8748 2759 26244 8276 t (by decide),
    Function.iterate_succ_apply, sd 26244 8276 13122 4138 t (by decide),
    Function.iterate_succ_apply, sd 13122 4138 6561 2069 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2821 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2821) < 8192 * t + 2821 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2821 24576 8462 t (by decide),
    Function.iterate_succ_apply, sd 24576 8462 12288 4231 t (by decide),
    Function.iterate_succ_apply, sm 12288 4231 36864 12692 t (by decide),
    Function.iterate_succ_apply, sd 36864 12692 18432 6346 t (by decide),
    Function.iterate_succ_apply, sd 18432 6346 9216 3173 t (by decide),
    Function.iterate_succ_apply, sm 9216 3173 27648 9518 t (by decide),
    Function.iterate_succ_apply, sd 27648 9518 13824 4759 t (by decide),
    Function.iterate_succ_apply, sm 13824 4759 41472 14276 t (by decide),
    Function.iterate_succ_apply, sd 41472 14276 20736 7138 t (by decide),
    Function.iterate_succ_apply, sd 20736 7138 10368 3569 t (by decide),
    Function.iterate_succ_apply, sm 10368 3569 31104 10706 t (by decide),
    Function.iterate_succ_apply, sd 31104 10706 15552 5353 t (by decide),
    Function.iterate_succ_apply, sm 15552 5353 46656 16058 t (by decide),
    Function.iterate_succ_apply, sd 46656 16058 23328 8029 t (by decide),
    Function.iterate_succ_apply, sm 23328 8029 69984 24086 t (by decide),
    Function.iterate_succ_apply, sd 69984 24086 34992 12043 t (by decide),
    Function.iterate_succ_apply, sm 34992 12043 104976 36128 t (by decide),
    Function.iterate_succ_apply, sd 104976 36128 52488 18064 t (by decide),
    Function.iterate_succ_apply, sd 52488 18064 26244 9032 t (by decide),
    Function.iterate_succ_apply, sd 26244 9032 13122 4516 t (by decide),
    Function.iterate_succ_apply, sd 13122 4516 6561 2258 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3077 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3077) < 8192 * t + 3077 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3077 24576 9230 t (by decide),
    Function.iterate_succ_apply, sd 24576 9230 12288 4615 t (by decide),
    Function.iterate_succ_apply, sm 12288 4615 36864 13844 t (by decide),
    Function.iterate_succ_apply, sd 36864 13844 18432 6922 t (by decide),
    Function.iterate_succ_apply, sd 18432 6922 9216 3461 t (by decide),
    Function.iterate_succ_apply, sm 9216 3461 27648 10382 t (by decide),
    Function.iterate_succ_apply, sd 27648 10382 13824 5191 t (by decide),
    Function.iterate_succ_apply, sm 13824 5191 41472 15572 t (by decide),
    Function.iterate_succ_apply, sd 41472 15572 20736 7786 t (by decide),
    Function.iterate_succ_apply, sd 20736 7786 10368 3893 t (by decide),
    Function.iterate_succ_apply, sm 10368 3893 31104 11678 t (by decide),
    Function.iterate_succ_apply, sd 31104 11678 15552 5839 t (by decide),
    Function.iterate_succ_apply, sm 15552 5839 46656 17516 t (by decide),
    Function.iterate_succ_apply, sd 46656 17516 23328 8758 t (by decide),
    Function.iterate_succ_apply, sd 23328 8758 11664 4379 t (by decide),
    Function.iterate_succ_apply, sm 11664 4379 34992 13136 t (by decide),
    Function.iterate_succ_apply, sd 34992 13136 17496 6568 t (by decide),
    Function.iterate_succ_apply, sd 17496 6568 8748 3284 t (by decide),
    Function.iterate_succ_apply, sd 8748 3284 4374 1642 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3089 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3089) < 8192 * t + 3089 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3089 24576 9266 t (by decide),
    Function.iterate_succ_apply, sd 24576 9266 12288 4633 t (by decide),
    Function.iterate_succ_apply, sm 12288 4633 36864 13898 t (by decide),
    Function.iterate_succ_apply, sd 36864 13898 18432 6949 t (by decide),
    Function.iterate_succ_apply, sm 18432 6949 55296 20846 t (by decide),
    Function.iterate_succ_apply, sd 55296 20846 27648 10423 t (by decide),
    Function.iterate_succ_apply, sm 27648 10423 82944 31268 t (by decide),
    Function.iterate_succ_apply, sd 82944 31268 41472 15634 t (by decide),
    Function.iterate_succ_apply, sd 41472 15634 20736 7817 t (by decide),
    Function.iterate_succ_apply, sm 20736 7817 62208 23450 t (by decide),
    Function.iterate_succ_apply, sd 62208 23450 31104 11725 t (by decide),
    Function.iterate_succ_apply, sm 31104 11725 93312 35174 t (by decide),
    Function.iterate_succ_apply, sd 93312 35174 46656 17587 t (by decide),
    Function.iterate_succ_apply, sm 46656 17587 139968 52760 t (by decide),
    Function.iterate_succ_apply, sd 139968 52760 69984 26380 t (by decide),
    Function.iterate_succ_apply, sd 69984 26380 34992 13190 t (by decide),
    Function.iterate_succ_apply, sd 34992 13190 17496 6595 t (by decide),
    Function.iterate_succ_apply, sm 17496 6595 52488 19784 t (by decide),
    Function.iterate_succ_apply, sd 52488 19784 26244 9892 t (by decide),
    Function.iterate_succ_apply, sd 26244 9892 13122 4946 t (by decide),
    Function.iterate_succ_apply, sd 13122 4946 6561 2473 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3097 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3097) < 8192 * t + 3097 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3097 24576 9290 t (by decide),
    Function.iterate_succ_apply, sd 24576 9290 12288 4645 t (by decide),
    Function.iterate_succ_apply, sm 12288 4645 36864 13934 t (by decide),
    Function.iterate_succ_apply, sd 36864 13934 18432 6967 t (by decide),
    Function.iterate_succ_apply, sm 18432 6967 55296 20900 t (by decide),
    Function.iterate_succ_apply, sd 55296 20900 27648 10450 t (by decide),
    Function.iterate_succ_apply, sd 27648 10450 13824 5225 t (by decide),
    Function.iterate_succ_apply, sm 13824 5225 41472 15674 t (by decide),
    Function.iterate_succ_apply, sd 41472 15674 20736 7837 t (by decide),
    Function.iterate_succ_apply, sm 20736 7837 62208 23510 t (by decide),
    Function.iterate_succ_apply, sd 62208 23510 31104 11755 t (by decide),
    Function.iterate_succ_apply, sm 31104 11755 93312 35264 t (by decide),
    Function.iterate_succ_apply, sd 93312 35264 46656 17632 t (by decide),
    Function.iterate_succ_apply, sd 46656 17632 23328 8816 t (by decide),
    Function.iterate_succ_apply, sd 23328 8816 11664 4408 t (by decide),
    Function.iterate_succ_apply, sd 11664 4408 5832 2204 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3333 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3333) < 8192 * t + 3333 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3333 24576 9998 t (by decide),
    Function.iterate_succ_apply, sd 24576 9998 12288 4999 t (by decide),
    Function.iterate_succ_apply, sm 12288 4999 36864 14996 t (by decide),
    Function.iterate_succ_apply, sd 36864 14996 18432 7498 t (by decide),
    Function.iterate_succ_apply, sd 18432 7498 9216 3749 t (by decide),
    Function.iterate_succ_apply, sm 9216 3749 27648 11246 t (by decide),
    Function.iterate_succ_apply, sd 27648 11246 13824 5623 t (by decide),
    Function.iterate_succ_apply, sm 13824 5623 41472 16868 t (by decide),
    Function.iterate_succ_apply, sd 41472 16868 20736 8434 t (by decide),
    Function.iterate_succ_apply, sd 20736 8434 10368 4217 t (by decide),
    Function.iterate_succ_apply, sm 10368 4217 31104 12650 t (by decide),
    Function.iterate_succ_apply, sd 31104 12650 15552 6325 t (by decide),
    Function.iterate_succ_apply, sm 15552 6325 46656 18974 t (by decide),
    Function.iterate_succ_apply, sd 46656 18974 23328 9487 t (by decide),
    Function.iterate_succ_apply, sm 23328 9487 69984 28460 t (by decide),
    Function.iterate_succ_apply, sd 69984 28460 34992 14230 t (by decide),
    Function.iterate_succ_apply, sd 34992 14230 17496 7115 t (by decide),
    Function.iterate_succ_apply, sm 17496 7115 52488 21344 t (by decide),
    Function.iterate_succ_apply, sd 52488 21344 26244 10672 t (by decide),
    Function.iterate_succ_apply, sd 26244 10672 13122 5336 t (by decide),
    Function.iterate_succ_apply, sd 13122 5336 6561 2668 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3361 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3361) < 8192 * t + 3361 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3361 24576 10082 t (by decide),
    Function.iterate_succ_apply, sd 24576 10082 12288 5041 t (by decide),
    Function.iterate_succ_apply, sm 12288 5041 36864 15122 t (by decide),
    Function.iterate_succ_apply, sd 36864 15122 18432 7561 t (by decide),
    Function.iterate_succ_apply, sm 18432 7561 55296 22682 t (by decide),
    Function.iterate_succ_apply, sd 55296 22682 27648 11341 t (by decide),
    Function.iterate_succ_apply, sm 27648 11341 82944 34022 t (by decide),
    Function.iterate_succ_apply, sd 82944 34022 41472 17011 t (by decide),
    Function.iterate_succ_apply, sm 41472 17011 124416 51032 t (by decide),
    Function.iterate_succ_apply, sd 124416 51032 62208 25516 t (by decide),
    Function.iterate_succ_apply, sd 62208 25516 31104 12758 t (by decide),
    Function.iterate_succ_apply, sd 31104 12758 15552 6379 t (by decide),
    Function.iterate_succ_apply, sm 15552 6379 46656 19136 t (by decide),
    Function.iterate_succ_apply, sd 46656 19136 23328 9568 t (by decide),
    Function.iterate_succ_apply, sd 23328 9568 11664 4784 t (by decide),
    Function.iterate_succ_apply, sd 11664 4784 5832 2392 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3589 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3589) < 8192 * t + 3589 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3589 24576 10766 t (by decide),
    Function.iterate_succ_apply, sd 24576 10766 12288 5383 t (by decide),
    Function.iterate_succ_apply, sm 12288 5383 36864 16148 t (by decide),
    Function.iterate_succ_apply, sd 36864 16148 18432 8074 t (by decide),
    Function.iterate_succ_apply, sd 18432 8074 9216 4037 t (by decide),
    Function.iterate_succ_apply, sm 9216 4037 27648 12110 t (by decide),
    Function.iterate_succ_apply, sd 27648 12110 13824 6055 t (by decide),
    Function.iterate_succ_apply, sm 13824 6055 41472 18164 t (by decide),
    Function.iterate_succ_apply, sd 41472 18164 20736 9082 t (by decide),
    Function.iterate_succ_apply, sd 20736 9082 10368 4541 t (by decide),
    Function.iterate_succ_apply, sm 10368 4541 31104 13622 t (by decide),
    Function.iterate_succ_apply, sd 31104 13622 15552 6811 t (by decide),
    Function.iterate_succ_apply, sm 15552 6811 46656 20432 t (by decide),
    Function.iterate_succ_apply, sd 46656 20432 23328 10216 t (by decide),
    Function.iterate_succ_apply, sd 23328 10216 11664 5108 t (by decide),
    Function.iterate_succ_apply, sd 11664 5108 5832 2554 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3865 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3865) < 8192 * t + 3865 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3865 24576 11594 t (by decide),
    Function.iterate_succ_apply, sd 24576 11594 12288 5797 t (by decide),
    Function.iterate_succ_apply, sm 12288 5797 36864 17390 t (by decide),
    Function.iterate_succ_apply, sd 36864 17390 18432 8695 t (by decide),
    Function.iterate_succ_apply, sm 18432 8695 55296 26084 t (by decide),
    Function.iterate_succ_apply, sd 55296 26084 27648 13042 t (by decide),
    Function.iterate_succ_apply, sd 27648 13042 13824 6521 t (by decide),
    Function.iterate_succ_apply, sm 13824 6521 41472 19562 t (by decide),
    Function.iterate_succ_apply, sd 41472 19562 20736 9781 t (by decide),
    Function.iterate_succ_apply, sm 20736 9781 62208 29342 t (by decide),
    Function.iterate_succ_apply, sd 62208 29342 31104 14671 t (by decide),
    Function.iterate_succ_apply, sm 31104 14671 93312 44012 t (by decide),
    Function.iterate_succ_apply, sd 93312 44012 46656 22006 t (by decide),
    Function.iterate_succ_apply, sd 46656 22006 23328 11003 t (by decide),
    Function.iterate_succ_apply, sm 23328 11003 69984 33008 t (by decide),
    Function.iterate_succ_apply, sd 69984 33008 34992 16504 t (by decide),
    Function.iterate_succ_apply, sd 34992 16504 17496 8252 t (by decide),
    Function.iterate_succ_apply, sd 17496 8252 8748 4126 t (by decide),
    Function.iterate_succ_apply, sd 8748 4126 4374 2063 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4101 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4101) < 8192 * t + 4101 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4101 24576 12302 t (by decide),
    Function.iterate_succ_apply, sd 24576 12302 12288 6151 t (by decide),
    Function.iterate_succ_apply, sm 12288 6151 36864 18452 t (by decide),
    Function.iterate_succ_apply, sd 36864 18452 18432 9226 t (by decide),
    Function.iterate_succ_apply, sd 18432 9226 9216 4613 t (by decide),
    Function.iterate_succ_apply, sm 9216 4613 27648 13838 t (by decide),
    Function.iterate_succ_apply, sd 27648 13838 13824 6919 t (by decide),
    Function.iterate_succ_apply, sm 13824 6919 41472 20756 t (by decide),
    Function.iterate_succ_apply, sd 41472 20756 20736 10378 t (by decide),
    Function.iterate_succ_apply, sd 20736 10378 10368 5189 t (by decide),
    Function.iterate_succ_apply, sm 10368 5189 31104 15566 t (by decide),
    Function.iterate_succ_apply, sd 31104 15566 15552 7783 t (by decide),
    Function.iterate_succ_apply, sm 15552 7783 46656 23348 t (by decide),
    Function.iterate_succ_apply, sd 46656 23348 23328 11674 t (by decide),
    Function.iterate_succ_apply, sd 23328 11674 11664 5837 t (by decide),
    Function.iterate_succ_apply, sm 11664 5837 34992 17510 t (by decide),
    Function.iterate_succ_apply, sd 34992 17510 17496 8755 t (by decide),
    Function.iterate_succ_apply, sm 17496 8755 52488 26264 t (by decide),
    Function.iterate_succ_apply, sd 52488 26264 26244 13132 t (by decide),
    Function.iterate_succ_apply, sd 26244 13132 13122 6566 t (by decide),
    Function.iterate_succ_apply, sd 13122 6566 6561 3283 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4113 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4113) < 8192 * t + 4113 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4113 24576 12338 t (by decide),
    Function.iterate_succ_apply, sd 24576 12338 12288 6169 t (by decide),
    Function.iterate_succ_apply, sm 12288 6169 36864 18506 t (by decide),
    Function.iterate_succ_apply, sd 36864 18506 18432 9253 t (by decide),
    Function.iterate_succ_apply, sm 18432 9253 55296 27758 t (by decide),
    Function.iterate_succ_apply, sd 55296 27758 27648 13879 t (by decide),
    Function.iterate_succ_apply, sm 27648 13879 82944 41636 t (by decide),
    Function.iterate_succ_apply, sd 82944 41636 41472 20818 t (by decide),
    Function.iterate_succ_apply, sd 41472 20818 20736 10409 t (by decide),
    Function.iterate_succ_apply, sm 20736 10409 62208 31226 t (by decide),
    Function.iterate_succ_apply, sd 62208 31226 31104 15613 t (by decide),
    Function.iterate_succ_apply, sm 31104 15613 93312 46838 t (by decide),
    Function.iterate_succ_apply, sd 93312 46838 46656 23419 t (by decide),
    Function.iterate_succ_apply, sm 46656 23419 139968 70256 t (by decide),
    Function.iterate_succ_apply, sd 139968 70256 69984 35128 t (by decide),
    Function.iterate_succ_apply, sd 69984 35128 34992 17564 t (by decide),
    Function.iterate_succ_apply, sd 34992 17564 17496 8782 t (by decide),
    Function.iterate_succ_apply, sd 17496 8782 8748 4391 t (by decide),
    Function.iterate_succ_apply, sm 8748 4391 26244 13172 t (by decide),
    Function.iterate_succ_apply, sd 26244 13172 13122 6586 t (by decide),
    Function.iterate_succ_apply, sd 13122 6586 6561 3293 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4121 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4121) < 8192 * t + 4121 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4121 24576 12362 t (by decide),
    Function.iterate_succ_apply, sd 24576 12362 12288 6181 t (by decide),
    Function.iterate_succ_apply, sm 12288 6181 36864 18542 t (by decide),
    Function.iterate_succ_apply, sd 36864 18542 18432 9271 t (by decide),
    Function.iterate_succ_apply, sm 18432 9271 55296 27812 t (by decide),
    Function.iterate_succ_apply, sd 55296 27812 27648 13906 t (by decide),
    Function.iterate_succ_apply, sd 27648 13906 13824 6953 t (by decide),
    Function.iterate_succ_apply, sm 13824 6953 41472 20858 t (by decide),
    Function.iterate_succ_apply, sd 41472 20858 20736 10429 t (by decide),
    Function.iterate_succ_apply, sm 20736 10429 62208 31286 t (by decide),
    Function.iterate_succ_apply, sd 62208 31286 31104 15643 t (by decide),
    Function.iterate_succ_apply, sm 31104 15643 93312 46928 t (by decide),
    Function.iterate_succ_apply, sd 93312 46928 46656 23464 t (by decide),
    Function.iterate_succ_apply, sd 46656 23464 23328 11732 t (by decide),
    Function.iterate_succ_apply, sd 23328 11732 11664 5866 t (by decide),
    Function.iterate_succ_apply, sd 11664 5866 5832 2933 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4129 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4129) < 8192 * t + 4129 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4129 24576 12386 t (by decide),
    Function.iterate_succ_apply, sd 24576 12386 12288 6193 t (by decide),
    Function.iterate_succ_apply, sm 12288 6193 36864 18578 t (by decide),
    Function.iterate_succ_apply, sd 36864 18578 18432 9289 t (by decide),
    Function.iterate_succ_apply, sm 18432 9289 55296 27866 t (by decide),
    Function.iterate_succ_apply, sd 55296 27866 27648 13933 t (by decide),
    Function.iterate_succ_apply, sm 27648 13933 82944 41798 t (by decide),
    Function.iterate_succ_apply, sd 82944 41798 41472 20899 t (by decide),
    Function.iterate_succ_apply, sm 41472 20899 124416 62696 t (by decide),
    Function.iterate_succ_apply, sd 124416 62696 62208 31348 t (by decide),
    Function.iterate_succ_apply, sd 62208 31348 31104 15674 t (by decide),
    Function.iterate_succ_apply, sd 31104 15674 15552 7837 t (by decide),
    Function.iterate_succ_apply, sm 15552 7837 46656 23510 t (by decide),
    Function.iterate_succ_apply, sd 46656 23510 23328 11755 t (by decide),
    Function.iterate_succ_apply, sm 23328 11755 69984 35264 t (by decide),
    Function.iterate_succ_apply, sd 69984 35264 34992 17632 t (by decide),
    Function.iterate_succ_apply, sd 34992 17632 17496 8816 t (by decide),
    Function.iterate_succ_apply, sd 17496 8816 8748 4408 t (by decide),
    Function.iterate_succ_apply, sd 8748 4408 4374 2204 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4357 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4357) < 8192 * t + 4357 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4357 24576 13070 t (by decide),
    Function.iterate_succ_apply, sd 24576 13070 12288 6535 t (by decide),
    Function.iterate_succ_apply, sm 12288 6535 36864 19604 t (by decide),
    Function.iterate_succ_apply, sd 36864 19604 18432 9802 t (by decide),
    Function.iterate_succ_apply, sd 18432 9802 9216 4901 t (by decide),
    Function.iterate_succ_apply, sm 9216 4901 27648 14702 t (by decide),
    Function.iterate_succ_apply, sd 27648 14702 13824 7351 t (by decide),
    Function.iterate_succ_apply, sm 13824 7351 41472 22052 t (by decide),
    Function.iterate_succ_apply, sd 41472 22052 20736 11026 t (by decide),
    Function.iterate_succ_apply, sd 20736 11026 10368 5513 t (by decide),
    Function.iterate_succ_apply, sm 10368 5513 31104 16538 t (by decide),
    Function.iterate_succ_apply, sd 31104 16538 15552 8269 t (by decide),
    Function.iterate_succ_apply, sm 15552 8269 46656 24806 t (by decide),
    Function.iterate_succ_apply, sd 46656 24806 23328 12403 t (by decide),
    Function.iterate_succ_apply, sm 23328 12403 69984 37208 t (by decide),
    Function.iterate_succ_apply, sd 69984 37208 34992 18604 t (by decide),
    Function.iterate_succ_apply, sd 34992 18604 17496 9302 t (by decide),
    Function.iterate_succ_apply, sd 17496 9302 8748 4651 t (by decide),
    Function.iterate_succ_apply, sm 8748 4651 26244 13952 t (by decide),
    Function.iterate_succ_apply, sd 26244 13952 13122 6976 t (by decide),
    Function.iterate_succ_apply, sd 13122 6976 6561 3488 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4385 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4385) < 8192 * t + 4385 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4385 24576 13154 t (by decide),
    Function.iterate_succ_apply, sd 24576 13154 12288 6577 t (by decide),
    Function.iterate_succ_apply, sm 12288 6577 36864 19730 t (by decide),
    Function.iterate_succ_apply, sd 36864 19730 18432 9865 t (by decide),
    Function.iterate_succ_apply, sm 18432 9865 55296 29594 t (by decide),
    Function.iterate_succ_apply, sd 55296 29594 27648 14797 t (by decide),
    Function.iterate_succ_apply, sm 27648 14797 82944 44390 t (by decide),
    Function.iterate_succ_apply, sd 82944 44390 41472 22195 t (by decide),
    Function.iterate_succ_apply, sm 41472 22195 124416 66584 t (by decide),
    Function.iterate_succ_apply, sd 124416 66584 62208 33292 t (by decide),
    Function.iterate_succ_apply, sd 62208 33292 31104 16646 t (by decide),
    Function.iterate_succ_apply, sd 31104 16646 15552 8323 t (by decide),
    Function.iterate_succ_apply, sm 15552 8323 46656 24968 t (by decide),
    Function.iterate_succ_apply, sd 46656 24968 23328 12484 t (by decide),
    Function.iterate_succ_apply, sd 23328 12484 11664 6242 t (by decide),
    Function.iterate_succ_apply, sd 11664 6242 5832 3121 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4613 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4613) < 8192 * t + 4613 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4613 24576 13838 t (by decide),
    Function.iterate_succ_apply, sd 24576 13838 12288 6919 t (by decide),
    Function.iterate_succ_apply, sm 12288 6919 36864 20756 t (by decide),
    Function.iterate_succ_apply, sd 36864 20756 18432 10378 t (by decide),
    Function.iterate_succ_apply, sd 18432 10378 9216 5189 t (by decide),
    Function.iterate_succ_apply, sm 9216 5189 27648 15566 t (by decide),
    Function.iterate_succ_apply, sd 27648 15566 13824 7783 t (by decide),
    Function.iterate_succ_apply, sm 13824 7783 41472 23348 t (by decide),
    Function.iterate_succ_apply, sd 41472 23348 20736 11674 t (by decide),
    Function.iterate_succ_apply, sd 20736 11674 10368 5837 t (by decide),
    Function.iterate_succ_apply, sm 10368 5837 31104 17510 t (by decide),
    Function.iterate_succ_apply, sd 31104 17510 15552 8755 t (by decide),
    Function.iterate_succ_apply, sm 15552 8755 46656 26264 t (by decide),
    Function.iterate_succ_apply, sd 46656 26264 23328 13132 t (by decide),
    Function.iterate_succ_apply, sd 23328 13132 11664 6566 t (by decide),
    Function.iterate_succ_apply, sd 11664 6566 5832 3283 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4633 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4633) < 8192 * t + 4633 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4633 24576 13898 t (by decide),
    Function.iterate_succ_apply, sd 24576 13898 12288 6949 t (by decide),
    Function.iterate_succ_apply, sm 12288 6949 36864 20846 t (by decide),
    Function.iterate_succ_apply, sd 36864 20846 18432 10423 t (by decide),
    Function.iterate_succ_apply, sm 18432 10423 55296 31268 t (by decide),
    Function.iterate_succ_apply, sd 55296 31268 27648 15634 t (by decide),
    Function.iterate_succ_apply, sd 27648 15634 13824 7817 t (by decide),
    Function.iterate_succ_apply, sm 13824 7817 41472 23450 t (by decide),
    Function.iterate_succ_apply, sd 41472 23450 20736 11725 t (by decide),
    Function.iterate_succ_apply, sm 20736 11725 62208 35174 t (by decide),
    Function.iterate_succ_apply, sd 62208 35174 31104 17587 t (by decide),
    Function.iterate_succ_apply, sm 31104 17587 93312 52760 t (by decide),
    Function.iterate_succ_apply, sd 93312 52760 46656 26380 t (by decide),
    Function.iterate_succ_apply, sd 46656 26380 23328 13190 t (by decide),
    Function.iterate_succ_apply, sd 23328 13190 11664 6595 t (by decide),
    Function.iterate_succ_apply, sm 11664 6595 34992 19784 t (by decide),
    Function.iterate_succ_apply, sd 34992 19784 17496 9892 t (by decide),
    Function.iterate_succ_apply, sd 17496 9892 8748 4946 t (by decide),
    Function.iterate_succ_apply, sd 8748 4946 4374 2473 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4641 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4641) < 8192 * t + 4641 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4641 24576 13922 t (by decide),
    Function.iterate_succ_apply, sd 24576 13922 12288 6961 t (by decide),
    Function.iterate_succ_apply, sm 12288 6961 36864 20882 t (by decide),
    Function.iterate_succ_apply, sd 36864 20882 18432 10441 t (by decide),
    Function.iterate_succ_apply, sm 18432 10441 55296 31322 t (by decide),
    Function.iterate_succ_apply, sd 55296 31322 27648 15661 t (by decide),
    Function.iterate_succ_apply, sm 27648 15661 82944 46982 t (by decide),
    Function.iterate_succ_apply, sd 82944 46982 41472 23491 t (by decide),
    Function.iterate_succ_apply, sm 41472 23491 124416 70472 t (by decide),
    Function.iterate_succ_apply, sd 124416 70472 62208 35236 t (by decide),
    Function.iterate_succ_apply, sd 62208 35236 31104 17618 t (by decide),
    Function.iterate_succ_apply, sd 31104 17618 15552 8809 t (by decide),
    Function.iterate_succ_apply, sm 15552 8809 46656 26426 t (by decide),
    Function.iterate_succ_apply, sd 46656 26426 23328 13213 t (by decide),
    Function.iterate_succ_apply, sm 23328 13213 69984 39638 t (by decide),
    Function.iterate_succ_apply, sd 69984 39638 34992 19819 t (by decide),
    Function.iterate_succ_apply, sm 34992 19819 104976 59456 t (by decide),
    Function.iterate_succ_apply, sd 104976 59456 52488 29728 t (by decide),
    Function.iterate_succ_apply, sd 52488 29728 26244 14864 t (by decide),
    Function.iterate_succ_apply, sd 26244 14864 13122 7432 t (by decide),
    Function.iterate_succ_apply, sd 13122 7432 6561 3716 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4897 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4897) < 8192 * t + 4897 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4897 24576 14690 t (by decide),
    Function.iterate_succ_apply, sd 24576 14690 12288 7345 t (by decide),
    Function.iterate_succ_apply, sm 12288 7345 36864 22034 t (by decide),
    Function.iterate_succ_apply, sd 36864 22034 18432 11017 t (by decide),
    Function.iterate_succ_apply, sm 18432 11017 55296 33050 t (by decide),
    Function.iterate_succ_apply, sd 55296 33050 27648 16525 t (by decide),
    Function.iterate_succ_apply, sm 27648 16525 82944 49574 t (by decide),
    Function.iterate_succ_apply, sd 82944 49574 41472 24787 t (by decide),
    Function.iterate_succ_apply, sm 41472 24787 124416 74360 t (by decide),
    Function.iterate_succ_apply, sd 124416 74360 62208 37180 t (by decide),
    Function.iterate_succ_apply, sd 62208 37180 31104 18590 t (by decide),
    Function.iterate_succ_apply, sd 31104 18590 15552 9295 t (by decide),
    Function.iterate_succ_apply, sm 15552 9295 46656 27884 t (by decide),
    Function.iterate_succ_apply, sd 46656 27884 23328 13942 t (by decide),
    Function.iterate_succ_apply, sd 23328 13942 11664 6971 t (by decide),
    Function.iterate_succ_apply, sm 11664 6971 34992 20912 t (by decide),
    Function.iterate_succ_apply, sd 34992 20912 17496 10456 t (by decide),
    Function.iterate_succ_apply, sd 17496 10456 8748 5228 t (by decide),
    Function.iterate_succ_apply, sd 8748 5228 4374 2614 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5125 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5125) < 8192 * t + 5125 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5125 24576 15374 t (by decide),
    Function.iterate_succ_apply, sd 24576 15374 12288 7687 t (by decide),
    Function.iterate_succ_apply, sm 12288 7687 36864 23060 t (by decide),
    Function.iterate_succ_apply, sd 36864 23060 18432 11530 t (by decide),
    Function.iterate_succ_apply, sd 18432 11530 9216 5765 t (by decide),
    Function.iterate_succ_apply, sm 9216 5765 27648 17294 t (by decide),
    Function.iterate_succ_apply, sd 27648 17294 13824 8647 t (by decide),
    Function.iterate_succ_apply, sm 13824 8647 41472 25940 t (by decide),
    Function.iterate_succ_apply, sd 41472 25940 20736 12970 t (by decide),
    Function.iterate_succ_apply, sd 20736 12970 10368 6485 t (by decide),
    Function.iterate_succ_apply, sm 10368 6485 31104 19454 t (by decide),
    Function.iterate_succ_apply, sd 31104 19454 15552 9727 t (by decide),
    Function.iterate_succ_apply, sm 15552 9727 46656 29180 t (by decide),
    Function.iterate_succ_apply, sd 46656 29180 23328 14590 t (by decide),
    Function.iterate_succ_apply, sd 23328 14590 11664 7295 t (by decide),
    Function.iterate_succ_apply, sm 11664 7295 34992 21884 t (by decide),
    Function.iterate_succ_apply, sd 34992 21884 17496 10942 t (by decide),
    Function.iterate_succ_apply, sd 17496 10942 8748 5471 t (by decide),
    Function.iterate_succ_apply, sm 8748 5471 26244 16412 t (by decide),
    Function.iterate_succ_apply, sd 26244 16412 13122 8206 t (by decide),
    Function.iterate_succ_apply, sd 13122 8206 6561 4103 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5145 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5145) < 8192 * t + 5145 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5145 24576 15434 t (by decide),
    Function.iterate_succ_apply, sd 24576 15434 12288 7717 t (by decide),
    Function.iterate_succ_apply, sm 12288 7717 36864 23150 t (by decide),
    Function.iterate_succ_apply, sd 36864 23150 18432 11575 t (by decide),
    Function.iterate_succ_apply, sm 18432 11575 55296 34724 t (by decide),
    Function.iterate_succ_apply, sd 55296 34724 27648 17362 t (by decide),
    Function.iterate_succ_apply, sd 27648 17362 13824 8681 t (by decide),
    Function.iterate_succ_apply, sm 13824 8681 41472 26042 t (by decide),
    Function.iterate_succ_apply, sd 41472 26042 20736 13021 t (by decide),
    Function.iterate_succ_apply, sm 20736 13021 62208 39062 t (by decide),
    Function.iterate_succ_apply, sd 62208 39062 31104 19531 t (by decide),
    Function.iterate_succ_apply, sm 31104 19531 93312 58592 t (by decide),
    Function.iterate_succ_apply, sd 93312 58592 46656 29296 t (by decide),
    Function.iterate_succ_apply, sd 46656 29296 23328 14648 t (by decide),
    Function.iterate_succ_apply, sd 23328 14648 11664 7324 t (by decide),
    Function.iterate_succ_apply, sd 11664 7324 5832 3662 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5153 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5153) < 8192 * t + 5153 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5153 24576 15458 t (by decide),
    Function.iterate_succ_apply, sd 24576 15458 12288 7729 t (by decide),
    Function.iterate_succ_apply, sm 12288 7729 36864 23186 t (by decide),
    Function.iterate_succ_apply, sd 36864 23186 18432 11593 t (by decide),
    Function.iterate_succ_apply, sm 18432 11593 55296 34778 t (by decide),
    Function.iterate_succ_apply, sd 55296 34778 27648 17389 t (by decide),
    Function.iterate_succ_apply, sm 27648 17389 82944 52166 t (by decide),
    Function.iterate_succ_apply, sd 82944 52166 41472 26083 t (by decide),
    Function.iterate_succ_apply, sm 41472 26083 124416 78248 t (by decide),
    Function.iterate_succ_apply, sd 124416 78248 62208 39124 t (by decide),
    Function.iterate_succ_apply, sd 62208 39124 31104 19562 t (by decide),
    Function.iterate_succ_apply, sd 31104 19562 15552 9781 t (by decide),
    Function.iterate_succ_apply, sm 15552 9781 46656 29342 t (by decide),
    Function.iterate_succ_apply, sd 46656 29342 23328 14671 t (by decide),
    Function.iterate_succ_apply, sm 23328 14671 69984 44012 t (by decide),
    Function.iterate_succ_apply, sd 69984 44012 34992 22006 t (by decide),
    Function.iterate_succ_apply, sd 34992 22006 17496 11003 t (by decide),
    Function.iterate_succ_apply, sm 17496 11003 52488 33008 t (by decide),
    Function.iterate_succ_apply, sd 52488 33008 26244 16504 t (by decide),
    Function.iterate_succ_apply, sd 26244 16504 13122 8252 t (by decide),
    Function.iterate_succ_apply, sd 13122 8252 6561 4126 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5409 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5409) < 8192 * t + 5409 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5409 24576 16226 t (by decide),
    Function.iterate_succ_apply, sd 24576 16226 12288 8113 t (by decide),
    Function.iterate_succ_apply, sm 12288 8113 36864 24338 t (by decide),
    Function.iterate_succ_apply, sd 36864 24338 18432 12169 t (by decide),
    Function.iterate_succ_apply, sm 18432 12169 55296 36506 t (by decide),
    Function.iterate_succ_apply, sd 55296 36506 27648 18253 t (by decide),
    Function.iterate_succ_apply, sm 27648 18253 82944 54758 t (by decide),
    Function.iterate_succ_apply, sd 82944 54758 41472 27379 t (by decide),
    Function.iterate_succ_apply, sm 41472 27379 124416 82136 t (by decide),
    Function.iterate_succ_apply, sd 124416 82136 62208 41068 t (by decide),
    Function.iterate_succ_apply, sd 62208 41068 31104 20534 t (by decide),
    Function.iterate_succ_apply, sd 31104 20534 15552 10267 t (by decide),
    Function.iterate_succ_apply, sm 15552 10267 46656 30800 t (by decide),
    Function.iterate_succ_apply, sd 46656 30800 23328 15400 t (by decide),
    Function.iterate_succ_apply, sd 23328 15400 11664 7700 t (by decide),
    Function.iterate_succ_apply, sd 11664 7700 5832 3850 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5637 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5637) < 8192 * t + 5637 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5637 24576 16910 t (by decide),
    Function.iterate_succ_apply, sd 24576 16910 12288 8455 t (by decide),
    Function.iterate_succ_apply, sm 12288 8455 36864 25364 t (by decide),
    Function.iterate_succ_apply, sd 36864 25364 18432 12682 t (by decide),
    Function.iterate_succ_apply, sd 18432 12682 9216 6341 t (by decide),
    Function.iterate_succ_apply, sm 9216 6341 27648 19022 t (by decide),
    Function.iterate_succ_apply, sd 27648 19022 13824 9511 t (by decide),
    Function.iterate_succ_apply, sm 13824 9511 41472 28532 t (by decide),
    Function.iterate_succ_apply, sd 41472 28532 20736 14266 t (by decide),
    Function.iterate_succ_apply, sd 20736 14266 10368 7133 t (by decide),
    Function.iterate_succ_apply, sm 10368 7133 31104 21398 t (by decide),
    Function.iterate_succ_apply, sd 31104 21398 15552 10699 t (by decide),
    Function.iterate_succ_apply, sm 15552 10699 46656 32096 t (by decide),
    Function.iterate_succ_apply, sd 46656 32096 23328 16048 t (by decide),
    Function.iterate_succ_apply, sd 23328 16048 11664 8024 t (by decide),
    Function.iterate_succ_apply, sd 11664 8024 5832 4012 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5921 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5921) < 8192 * t + 5921 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5921 24576 17762 t (by decide),
    Function.iterate_succ_apply, sd 24576 17762 12288 8881 t (by decide),
    Function.iterate_succ_apply, sm 12288 8881 36864 26642 t (by decide),
    Function.iterate_succ_apply, sd 36864 26642 18432 13321 t (by decide),
    Function.iterate_succ_apply, sm 18432 13321 55296 39962 t (by decide),
    Function.iterate_succ_apply, sd 55296 39962 27648 19981 t (by decide),
    Function.iterate_succ_apply, sm 27648 19981 82944 59942 t (by decide),
    Function.iterate_succ_apply, sd 82944 59942 41472 29971 t (by decide),
    Function.iterate_succ_apply, sm 41472 29971 124416 89912 t (by decide),
    Function.iterate_succ_apply, sd 124416 89912 62208 44956 t (by decide),
    Function.iterate_succ_apply, sd 62208 44956 31104 22478 t (by decide),
    Function.iterate_succ_apply, sd 31104 22478 15552 11239 t (by decide),
    Function.iterate_succ_apply, sm 15552 11239 46656 33716 t (by decide),
    Function.iterate_succ_apply, sd 46656 33716 23328 16858 t (by decide),
    Function.iterate_succ_apply, sd 23328 16858 11664 8429 t (by decide),
    Function.iterate_succ_apply, sm 11664 8429 34992 25286 t (by decide),
    Function.iterate_succ_apply, sd 34992 25286 17496 12643 t (by decide),
    Function.iterate_succ_apply, sm 17496 12643 52488 37928 t (by decide),
    Function.iterate_succ_apply, sd 52488 37928 26244 18964 t (by decide),
    Function.iterate_succ_apply, sd 26244 18964 13122 9482 t (by decide),
    Function.iterate_succ_apply, sd 13122 9482 6561 4741 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6161 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6161) < 8192 * t + 6161 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6161 24576 18482 t (by decide),
    Function.iterate_succ_apply, sd 24576 18482 12288 9241 t (by decide),
    Function.iterate_succ_apply, sm 12288 9241 36864 27722 t (by decide),
    Function.iterate_succ_apply, sd 36864 27722 18432 13861 t (by decide),
    Function.iterate_succ_apply, sm 18432 13861 55296 41582 t (by decide),
    Function.iterate_succ_apply, sd 55296 41582 27648 20791 t (by decide),
    Function.iterate_succ_apply, sm 27648 20791 82944 62372 t (by decide),
    Function.iterate_succ_apply, sd 82944 62372 41472 31186 t (by decide),
    Function.iterate_succ_apply, sd 41472 31186 20736 15593 t (by decide),
    Function.iterate_succ_apply, sm 20736 15593 62208 46778 t (by decide),
    Function.iterate_succ_apply, sd 62208 46778 31104 23389 t (by decide),
    Function.iterate_succ_apply, sm 31104 23389 93312 70166 t (by decide),
    Function.iterate_succ_apply, sd 93312 70166 46656 35083 t (by decide),
    Function.iterate_succ_apply, sm 46656 35083 139968 105248 t (by decide),
    Function.iterate_succ_apply, sd 139968 105248 69984 52624 t (by decide),
    Function.iterate_succ_apply, sd 69984 52624 34992 26312 t (by decide),
    Function.iterate_succ_apply, sd 34992 26312 17496 13156 t (by decide),
    Function.iterate_succ_apply, sd 17496 13156 8748 6578 t (by decide),
    Function.iterate_succ_apply, sd 8748 6578 4374 3289 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6169 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6169) < 8192 * t + 6169 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6169 24576 18506 t (by decide),
    Function.iterate_succ_apply, sd 24576 18506 12288 9253 t (by decide),
    Function.iterate_succ_apply, sm 12288 9253 36864 27758 t (by decide),
    Function.iterate_succ_apply, sd 36864 27758 18432 13879 t (by decide),
    Function.iterate_succ_apply, sm 18432 13879 55296 41636 t (by decide),
    Function.iterate_succ_apply, sd 55296 41636 27648 20818 t (by decide),
    Function.iterate_succ_apply, sd 27648 20818 13824 10409 t (by decide),
    Function.iterate_succ_apply, sm 13824 10409 41472 31226 t (by decide),
    Function.iterate_succ_apply, sd 41472 31226 20736 15613 t (by decide),
    Function.iterate_succ_apply, sm 20736 15613 62208 46838 t (by decide),
    Function.iterate_succ_apply, sd 62208 46838 31104 23419 t (by decide),
    Function.iterate_succ_apply, sm 31104 23419 93312 70256 t (by decide),
    Function.iterate_succ_apply, sd 93312 70256 46656 35128 t (by decide),
    Function.iterate_succ_apply, sd 46656 35128 23328 17564 t (by decide),
    Function.iterate_succ_apply, sd 23328 17564 11664 8782 t (by decide),
    Function.iterate_succ_apply, sd 11664 8782 5832 4391 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6177 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6177) < 8192 * t + 6177 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6177 24576 18530 t (by decide),
    Function.iterate_succ_apply, sd 24576 18530 12288 9265 t (by decide),
    Function.iterate_succ_apply, sm 12288 9265 36864 27794 t (by decide),
    Function.iterate_succ_apply, sd 36864 27794 18432 13897 t (by decide),
    Function.iterate_succ_apply, sm 18432 13897 55296 41690 t (by decide),
    Function.iterate_succ_apply, sd 55296 41690 27648 20845 t (by decide),
    Function.iterate_succ_apply, sm 27648 20845 82944 62534 t (by decide),
    Function.iterate_succ_apply, sd 82944 62534 41472 31267 t (by decide),
    Function.iterate_succ_apply, sm 41472 31267 124416 93800 t (by decide),
    Function.iterate_succ_apply, sd 124416 93800 62208 46900 t (by decide),
    Function.iterate_succ_apply, sd 62208 46900 31104 23450 t (by decide),
    Function.iterate_succ_apply, sd 31104 23450 15552 11725 t (by decide),
    Function.iterate_succ_apply, sm 15552 11725 46656 35174 t (by decide),
    Function.iterate_succ_apply, sd 46656 35174 23328 17587 t (by decide),
    Function.iterate_succ_apply, sm 23328 17587 69984 52760 t (by decide),
    Function.iterate_succ_apply, sd 69984 52760 34992 26380 t (by decide),
    Function.iterate_succ_apply, sd 34992 26380 17496 13190 t (by decide),
    Function.iterate_succ_apply, sd 17496 13190 8748 6595 t (by decide),
    Function.iterate_succ_apply, sm 8748 6595 26244 19784 t (by decide),
    Function.iterate_succ_apply, sd 26244 19784 13122 9892 t (by decide),
    Function.iterate_succ_apply, sd 13122 9892 6561 4946 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6405 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6405) < 8192 * t + 6405 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6405 24576 19214 t (by decide),
    Function.iterate_succ_apply, sd 24576 19214 12288 9607 t (by decide),
    Function.iterate_succ_apply, sm 12288 9607 36864 28820 t (by decide),
    Function.iterate_succ_apply, sd 36864 28820 18432 14410 t (by decide),
    Function.iterate_succ_apply, sd 18432 14410 9216 7205 t (by decide),
    Function.iterate_succ_apply, sm 9216 7205 27648 21614 t (by decide),
    Function.iterate_succ_apply, sd 27648 21614 13824 10807 t (by decide),
    Function.iterate_succ_apply, sm 13824 10807 41472 32420 t (by decide),
    Function.iterate_succ_apply, sd 41472 32420 20736 16210 t (by decide),
    Function.iterate_succ_apply, sd 20736 16210 10368 8105 t (by decide),
    Function.iterate_succ_apply, sm 10368 8105 31104 24314 t (by decide),
    Function.iterate_succ_apply, sd 31104 24314 15552 12157 t (by decide),
    Function.iterate_succ_apply, sm 15552 12157 46656 36470 t (by decide),
    Function.iterate_succ_apply, sd 46656 36470 23328 18235 t (by decide),
    Function.iterate_succ_apply, sm 23328 18235 69984 54704 t (by decide),
    Function.iterate_succ_apply, sd 69984 54704 34992 27352 t (by decide),
    Function.iterate_succ_apply, sd 34992 27352 17496 13676 t (by decide),
    Function.iterate_succ_apply, sd 17496 13676 8748 6838 t (by decide),
    Function.iterate_succ_apply, sd 8748 6838 4374 3419 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6433 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6433) < 8192 * t + 6433 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6433 24576 19298 t (by decide),
    Function.iterate_succ_apply, sd 24576 19298 12288 9649 t (by decide),
    Function.iterate_succ_apply, sm 12288 9649 36864 28946 t (by decide),
    Function.iterate_succ_apply, sd 36864 28946 18432 14473 t (by decide),
    Function.iterate_succ_apply, sm 18432 14473 55296 43418 t (by decide),
    Function.iterate_succ_apply, sd 55296 43418 27648 21709 t (by decide),
    Function.iterate_succ_apply, sm 27648 21709 82944 65126 t (by decide),
    Function.iterate_succ_apply, sd 82944 65126 41472 32563 t (by decide),
    Function.iterate_succ_apply, sm 41472 32563 124416 97688 t (by decide),
    Function.iterate_succ_apply, sd 124416 97688 62208 48844 t (by decide),
    Function.iterate_succ_apply, sd 62208 48844 31104 24422 t (by decide),
    Function.iterate_succ_apply, sd 31104 24422 15552 12211 t (by decide),
    Function.iterate_succ_apply, sm 15552 12211 46656 36632 t (by decide),
    Function.iterate_succ_apply, sd 46656 36632 23328 18316 t (by decide),
    Function.iterate_succ_apply, sd 23328 18316 11664 9158 t (by decide),
    Function.iterate_succ_apply, sd 11664 9158 5832 4579 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6661 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6661) < 8192 * t + 6661 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6661 24576 19982 t (by decide),
    Function.iterate_succ_apply, sd 24576 19982 12288 9991 t (by decide),
    Function.iterate_succ_apply, sm 12288 9991 36864 29972 t (by decide),
    Function.iterate_succ_apply, sd 36864 29972 18432 14986 t (by decide),
    Function.iterate_succ_apply, sd 18432 14986 9216 7493 t (by decide),
    Function.iterate_succ_apply, sm 9216 7493 27648 22478 t (by decide),
    Function.iterate_succ_apply, sd 27648 22478 13824 11239 t (by decide),
    Function.iterate_succ_apply, sm 13824 11239 41472 33716 t (by decide),
    Function.iterate_succ_apply, sd 41472 33716 20736 16858 t (by decide),
    Function.iterate_succ_apply, sd 20736 16858 10368 8429 t (by decide),
    Function.iterate_succ_apply, sm 10368 8429 31104 25286 t (by decide),
    Function.iterate_succ_apply, sd 31104 25286 15552 12643 t (by decide),
    Function.iterate_succ_apply, sm 15552 12643 46656 37928 t (by decide),
    Function.iterate_succ_apply, sd 46656 37928 23328 18964 t (by decide),
    Function.iterate_succ_apply, sd 23328 18964 11664 9482 t (by decide),
    Function.iterate_succ_apply, sd 11664 9482 5832 4741 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6945 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6945) < 8192 * t + 6945 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6945 24576 20834 t (by decide),
    Function.iterate_succ_apply, sd 24576 20834 12288 10417 t (by decide),
    Function.iterate_succ_apply, sm 12288 10417 36864 31250 t (by decide),
    Function.iterate_succ_apply, sd 36864 31250 18432 15625 t (by decide),
    Function.iterate_succ_apply, sm 18432 15625 55296 46874 t (by decide),
    Function.iterate_succ_apply, sd 55296 46874 27648 23437 t (by decide),
    Function.iterate_succ_apply, sm 27648 23437 82944 70310 t (by decide),
    Function.iterate_succ_apply, sd 82944 70310 41472 35155 t (by decide),
    Function.iterate_succ_apply, sm 41472 35155 124416 105464 t (by decide),
    Function.iterate_succ_apply, sd 124416 105464 62208 52732 t (by decide),
    Function.iterate_succ_apply, sd 62208 52732 31104 26366 t (by decide),
    Function.iterate_succ_apply, sd 31104 26366 15552 13183 t (by decide),
    Function.iterate_succ_apply, sm 15552 13183 46656 39548 t (by decide),
    Function.iterate_succ_apply, sd 46656 39548 23328 19774 t (by decide),
    Function.iterate_succ_apply, sd 23328 19774 11664 9887 t (by decide),
    Function.iterate_succ_apply, sm 11664 9887 34992 29660 t (by decide),
    Function.iterate_succ_apply, sd 34992 29660 17496 14830 t (by decide),
    Function.iterate_succ_apply, sd 17496 14830 8748 7415 t (by decide),
    Function.iterate_succ_apply, sm 8748 7415 26244 22244 t (by decide),
    Function.iterate_succ_apply, sd 26244 22244 13122 11122 t (by decide),
    Function.iterate_succ_apply, sd 13122 11122 6561 5561 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7173 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7173) < 8192 * t + 7173 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7173 24576 21518 t (by decide),
    Function.iterate_succ_apply, sd 24576 21518 12288 10759 t (by decide),
    Function.iterate_succ_apply, sm 12288 10759 36864 32276 t (by decide),
    Function.iterate_succ_apply, sd 36864 32276 18432 16138 t (by decide),
    Function.iterate_succ_apply, sd 18432 16138 9216 8069 t (by decide),
    Function.iterate_succ_apply, sm 9216 8069 27648 24206 t (by decide),
    Function.iterate_succ_apply, sd 27648 24206 13824 12103 t (by decide),
    Function.iterate_succ_apply, sm 13824 12103 41472 36308 t (by decide),
    Function.iterate_succ_apply, sd 41472 36308 20736 18154 t (by decide),
    Function.iterate_succ_apply, sd 20736 18154 10368 9077 t (by decide),
    Function.iterate_succ_apply, sm 10368 9077 31104 27230 t (by decide),
    Function.iterate_succ_apply, sd 31104 27230 15552 13615 t (by decide),
    Function.iterate_succ_apply, sm 15552 13615 46656 40844 t (by decide),
    Function.iterate_succ_apply, sd 46656 40844 23328 20422 t (by decide),
    Function.iterate_succ_apply, sd 23328 20422 11664 10211 t (by decide),
    Function.iterate_succ_apply, sm 11664 10211 34992 30632 t (by decide),
    Function.iterate_succ_apply, sd 34992 30632 17496 15316 t (by decide),
    Function.iterate_succ_apply, sd 17496 15316 8748 7658 t (by decide),
    Function.iterate_succ_apply, sd 8748 7658 4374 3829 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7193 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7193) < 8192 * t + 7193 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7193 24576 21578 t (by decide),
    Function.iterate_succ_apply, sd 24576 21578 12288 10789 t (by decide),
    Function.iterate_succ_apply, sm 12288 10789 36864 32366 t (by decide),
    Function.iterate_succ_apply, sd 36864 32366 18432 16183 t (by decide),
    Function.iterate_succ_apply, sm 18432 16183 55296 48548 t (by decide),
    Function.iterate_succ_apply, sd 55296 48548 27648 24274 t (by decide),
    Function.iterate_succ_apply, sd 27648 24274 13824 12137 t (by decide),
    Function.iterate_succ_apply, sm 13824 12137 41472 36410 t (by decide),
    Function.iterate_succ_apply, sd 41472 36410 20736 18205 t (by decide),
    Function.iterate_succ_apply, sm 20736 18205 62208 54614 t (by decide),
    Function.iterate_succ_apply, sd 62208 54614 31104 27307 t (by decide),
    Function.iterate_succ_apply, sm 31104 27307 93312 81920 t (by decide),
    Function.iterate_succ_apply, sd 93312 81920 46656 40960 t (by decide),
    Function.iterate_succ_apply, sd 46656 40960 23328 20480 t (by decide),
    Function.iterate_succ_apply, sd 23328 20480 11664 10240 t (by decide),
    Function.iterate_succ_apply, sd 11664 10240 5832 5120 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7457 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7457) < 8192 * t + 7457 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7457 24576 22370 t (by decide),
    Function.iterate_succ_apply, sd 24576 22370 12288 11185 t (by decide),
    Function.iterate_succ_apply, sm 12288 11185 36864 33554 t (by decide),
    Function.iterate_succ_apply, sd 36864 33554 18432 16777 t (by decide),
    Function.iterate_succ_apply, sm 18432 16777 55296 50330 t (by decide),
    Function.iterate_succ_apply, sd 55296 50330 27648 25165 t (by decide),
    Function.iterate_succ_apply, sm 27648 25165 82944 75494 t (by decide),
    Function.iterate_succ_apply, sd 82944 75494 41472 37747 t (by decide),
    Function.iterate_succ_apply, sm 41472 37747 124416 113240 t (by decide),
    Function.iterate_succ_apply, sd 124416 113240 62208 56620 t (by decide),
    Function.iterate_succ_apply, sd 62208 56620 31104 28310 t (by decide),
    Function.iterate_succ_apply, sd 31104 28310 15552 14155 t (by decide),
    Function.iterate_succ_apply, sm 15552 14155 46656 42464 t (by decide),
    Function.iterate_succ_apply, sd 46656 42464 23328 21232 t (by decide),
    Function.iterate_succ_apply, sd 23328 21232 11664 10616 t (by decide),
    Function.iterate_succ_apply, sd 11664 10616 5832 5308 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7685 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7685) < 8192 * t + 7685 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7685 24576 23054 t (by decide),
    Function.iterate_succ_apply, sd 24576 23054 12288 11527 t (by decide),
    Function.iterate_succ_apply, sm 12288 11527 36864 34580 t (by decide),
    Function.iterate_succ_apply, sd 36864 34580 18432 17290 t (by decide),
    Function.iterate_succ_apply, sd 18432 17290 9216 8645 t (by decide),
    Function.iterate_succ_apply, sm 9216 8645 27648 25934 t (by decide),
    Function.iterate_succ_apply, sd 27648 25934 13824 12967 t (by decide),
    Function.iterate_succ_apply, sm 13824 12967 41472 38900 t (by decide),
    Function.iterate_succ_apply, sd 41472 38900 20736 19450 t (by decide),
    Function.iterate_succ_apply, sd 20736 19450 10368 9725 t (by decide),
    Function.iterate_succ_apply, sm 10368 9725 31104 29174 t (by decide),
    Function.iterate_succ_apply, sd 31104 29174 15552 14587 t (by decide),
    Function.iterate_succ_apply, sm 15552 14587 46656 43760 t (by decide),
    Function.iterate_succ_apply, sd 46656 43760 23328 21880 t (by decide),
    Function.iterate_succ_apply, sd 23328 21880 11664 10940 t (by decide),
    Function.iterate_succ_apply, sd 11664 10940 5832 5470 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7937 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7937) < 8192 * t + 7937 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7937 24576 23810 t (by decide),
    Function.iterate_succ_apply, sd 24576 23810 12288 11905 t (by decide),
    Function.iterate_succ_apply, sm 12288 11905 36864 35714 t (by decide),
    Function.iterate_succ_apply, sd 36864 35714 18432 17857 t (by decide),
    Function.iterate_succ_apply, sm 18432 17857 55296 53570 t (by decide),
    Function.iterate_succ_apply, sd 55296 53570 27648 26785 t (by decide),
    Function.iterate_succ_apply, sm 27648 26785 82944 80354 t (by decide),
    Function.iterate_succ_apply, sd 82944 80354 41472 40177 t (by decide),
    Function.iterate_succ_apply, sm 41472 40177 124416 120530 t (by decide),
    Function.iterate_succ_apply, sd 124416 120530 62208 60265 t (by decide),
    Function.iterate_succ_apply, sm 62208 60265 186624 180794 t (by decide),
    Function.iterate_succ_apply, sd 186624 180794 93312 90397 t (by decide),
    Function.iterate_succ_apply, sm 93312 90397 279936 271190 t (by decide),
    Function.iterate_succ_apply, sd 279936 271190 139968 135595 t (by decide),
    Function.iterate_succ_apply, sm 139968 135595 419904 406784 t (by decide),
    Function.iterate_succ_apply, sd 419904 406784 209952 203392 t (by decide),
    Function.iterate_succ_apply, sd 209952 203392 104976 101696 t (by decide),
    Function.iterate_succ_apply, sd 104976 101696 52488 50848 t (by decide),
    Function.iterate_succ_apply, sd 52488 50848 26244 25424 t (by decide),
    Function.iterate_succ_apply, sd 26244 25424 13122 12712 t (by decide),
    Function.iterate_succ_apply, sd 13122 12712 6561 6356 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7961 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7961) < 8192 * t + 7961 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7961 24576 23882 t (by decide),
    Function.iterate_succ_apply, sd 24576 23882 12288 11941 t (by decide),
    Function.iterate_succ_apply, sm 12288 11941 36864 35822 t (by decide),
    Function.iterate_succ_apply, sd 36864 35822 18432 17911 t (by decide),
    Function.iterate_succ_apply, sm 18432 17911 55296 53732 t (by decide),
    Function.iterate_succ_apply, sd 55296 53732 27648 26866 t (by decide),
    Function.iterate_succ_apply, sd 27648 26866 13824 13433 t (by decide),
    Function.iterate_succ_apply, sm 13824 13433 41472 40298 t (by decide),
    Function.iterate_succ_apply, sd 41472 40298 20736 20149 t (by decide),
    Function.iterate_succ_apply, sm 20736 20149 62208 60446 t (by decide),
    Function.iterate_succ_apply, sd 62208 60446 31104 30223 t (by decide),
    Function.iterate_succ_apply, sm 31104 30223 93312 90668 t (by decide),
    Function.iterate_succ_apply, sd 93312 90668 46656 45334 t (by decide),
    Function.iterate_succ_apply, sd 46656 45334 23328 22667 t (by decide),
    Function.iterate_succ_apply, sm 23328 22667 69984 68000 t (by decide),
    Function.iterate_succ_apply, sd 69984 68000 34992 34000 t (by decide),
    Function.iterate_succ_apply, sd 34992 34000 17496 17000 t (by decide),
    Function.iterate_succ_apply, sd 17496 17000 8748 8500 t (by decide),
    Function.iterate_succ_apply, sd 8748 8500 4374 4250 t (by decide), Function.iterate_zero_apply]
  omega

end OMA.Q1A081169

theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1.H1 := by
  intro y _ _ _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show y = 8192 * (y / 8192) + 25 by omega]; exact OMA.Q1A081169.d25 _
  · rw [show y = 8192 * (y / 8192) + 33 by omega]; exact OMA.Q1A081169.d33 _
  · rw [show y = 8192 * (y / 8192) + 281 by omega]; exact OMA.Q1A081169.d281 _
  · rw [show y = 8192 * (y / 8192) + 289 by omega]; exact OMA.Q1A081169.d289 _
  · rw [show y = 8192 * (y / 8192) + 517 by omega]; exact OMA.Q1A081169.d517 _
  · rw [show y = 8192 * (y / 8192) + 537 by omega]; exact OMA.Q1A081169.d537 _
  · rw [show y = 8192 * (y / 8192) + 793 by omega]; exact OMA.Q1A081169.d793 _
  · rw [show y = 8192 * (y / 8192) + 801 by omega]; exact OMA.Q1A081169.d801 _
  · rw [show y = 8192 * (y / 8192) + 1049 by omega]; exact OMA.Q1A081169.d1049 _
  · rw [show y = 8192 * (y / 8192) + 1313 by omega]; exact OMA.Q1A081169.d1313 _
  · rw [show y = 8192 * (y / 8192) + 1541 by omega]; exact OMA.Q1A081169.d1541 _
  · rw [show y = 8192 * (y / 8192) + 1561 by omega]; exact OMA.Q1A081169.d1561 _
  · rw [show y = 8192 * (y / 8192) + 1817 by omega]; exact OMA.Q1A081169.d1817 _
  · rw [show y = 8192 * (y / 8192) + 2065 by omega]; exact OMA.Q1A081169.d2065 _
  · rw [show y = 8192 * (y / 8192) + 2073 by omega]; exact OMA.Q1A081169.d2073 _
  · rw [show y = 8192 * (y / 8192) + 2309 by omega]; exact OMA.Q1A081169.d2309 _
  · rw [show y = 8192 * (y / 8192) + 2321 by omega]; exact OMA.Q1A081169.d2321 _
  · rw [show y = 8192 * (y / 8192) + 2337 by omega]; exact OMA.Q1A081169.d2337 _
  · rw [show y = 8192 * (y / 8192) + 2565 by omega]; exact OMA.Q1A081169.d2565 _
  · rw [show y = 8192 * (y / 8192) + 2577 by omega]; exact OMA.Q1A081169.d2577 _
  · rw [show y = 8192 * (y / 8192) + 2585 by omega]; exact OMA.Q1A081169.d2585 _
  · rw [show y = 8192 * (y / 8192) + 2821 by omega]; exact OMA.Q1A081169.d2821 _
  · rw [show y = 8192 * (y / 8192) + 3077 by omega]; exact OMA.Q1A081169.d3077 _
  · rw [show y = 8192 * (y / 8192) + 3089 by omega]; exact OMA.Q1A081169.d3089 _
  · rw [show y = 8192 * (y / 8192) + 3097 by omega]; exact OMA.Q1A081169.d3097 _
  · rw [show y = 8192 * (y / 8192) + 3333 by omega]; exact OMA.Q1A081169.d3333 _
  · rw [show y = 8192 * (y / 8192) + 3361 by omega]; exact OMA.Q1A081169.d3361 _
  · rw [show y = 8192 * (y / 8192) + 3589 by omega]; exact OMA.Q1A081169.d3589 _
  · rw [show y = 8192 * (y / 8192) + 3865 by omega]; exact OMA.Q1A081169.d3865 _
  · rw [show y = 8192 * (y / 8192) + 4101 by omega]; exact OMA.Q1A081169.d4101 _
  · rw [show y = 8192 * (y / 8192) + 4113 by omega]; exact OMA.Q1A081169.d4113 _
  · rw [show y = 8192 * (y / 8192) + 4121 by omega]; exact OMA.Q1A081169.d4121 _
  · rw [show y = 8192 * (y / 8192) + 4129 by omega]; exact OMA.Q1A081169.d4129 _
  · rw [show y = 8192 * (y / 8192) + 4357 by omega]; exact OMA.Q1A081169.d4357 _
  · rw [show y = 8192 * (y / 8192) + 4385 by omega]; exact OMA.Q1A081169.d4385 _
  · rw [show y = 8192 * (y / 8192) + 4613 by omega]; exact OMA.Q1A081169.d4613 _
  · rw [show y = 8192 * (y / 8192) + 4633 by omega]; exact OMA.Q1A081169.d4633 _
  · rw [show y = 8192 * (y / 8192) + 4641 by omega]; exact OMA.Q1A081169.d4641 _
  · rw [show y = 8192 * (y / 8192) + 4897 by omega]; exact OMA.Q1A081169.d4897 _
  · rw [show y = 8192 * (y / 8192) + 5125 by omega]; exact OMA.Q1A081169.d5125 _
  · rw [show y = 8192 * (y / 8192) + 5145 by omega]; exact OMA.Q1A081169.d5145 _
  · rw [show y = 8192 * (y / 8192) + 5153 by omega]; exact OMA.Q1A081169.d5153 _
  · rw [show y = 8192 * (y / 8192) + 5409 by omega]; exact OMA.Q1A081169.d5409 _
  · rw [show y = 8192 * (y / 8192) + 5637 by omega]; exact OMA.Q1A081169.d5637 _
  · rw [show y = 8192 * (y / 8192) + 5921 by omega]; exact OMA.Q1A081169.d5921 _
  · rw [show y = 8192 * (y / 8192) + 6161 by omega]; exact OMA.Q1A081169.d6161 _
  · rw [show y = 8192 * (y / 8192) + 6169 by omega]; exact OMA.Q1A081169.d6169 _
  · rw [show y = 8192 * (y / 8192) + 6177 by omega]; exact OMA.Q1A081169.d6177 _
  · rw [show y = 8192 * (y / 8192) + 6405 by omega]; exact OMA.Q1A081169.d6405 _
  · rw [show y = 8192 * (y / 8192) + 6433 by omega]; exact OMA.Q1A081169.d6433 _
  · rw [show y = 8192 * (y / 8192) + 6661 by omega]; exact OMA.Q1A081169.d6661 _
  · rw [show y = 8192 * (y / 8192) + 6945 by omega]; exact OMA.Q1A081169.d6945 _
  · rw [show y = 8192 * (y / 8192) + 7173 by omega]; exact OMA.Q1A081169.d7173 _
  · rw [show y = 8192 * (y / 8192) + 7193 by omega]; exact OMA.Q1A081169.d7193 _
  · rw [show y = 8192 * (y / 8192) + 7457 by omega]; exact OMA.Q1A081169.d7457 _
  · rw [show y = 8192 * (y / 8192) + 7685 by omega]; exact OMA.Q1A081169.d7685 _
  · rw [show y = 8192 * (y / 8192) + 7937 by omega]; exact OMA.Q1A081169.d7937 _
  · rw [show y = 8192 * (y / 8192) + 7961 by omega]; exact OMA.Q1A081169.d7961 _
