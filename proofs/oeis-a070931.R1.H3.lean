import OMAReductions.R_oeis_a070931_R1
import Mathlib

namespace OMA.Sol_oeis_a070931_R1_H3
open OMA.S_oeis_a070931

theorem cube_eq (k c : ℕ) (h1 : k ^ 2 ≤ c ^ 3) (h2 : ((c : ℤ) - 1) ^ 3 < (k : ℤ) ^ 2) :
    minCube k = c ^ 3 - k ^ 2 := by
  have e : ((c ^ 3 - k ^ 2 : ℕ) : ℤ) = (c : ℤ) ^ 3 - (k : ℤ) ^ 2 := by
    push_cast [Nat.cast_sub h1]
    ring
  unfold minCube
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨c, e.symm⟩
  · refine le_csInf ⟨c ^ 3 - k ^ 2, c, e.symm⟩ ?_
    rintro v ⟨x, hx⟩
    have hv : (0 : ℤ) ≤ v := by positivity
    have hxc : (c : ℤ) ≤ x := by
      by_contra hlt
      rw [not_le] at hlt
      have hle : x ≤ (c : ℤ) - 1 := by omega
      have : x ^ 3 ≤ ((c : ℤ) - 1) ^ 3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (sq_nonneg (x + ((c : ℤ) - 1)))
          (add_nonneg (sq_nonneg x) (sq_nonneg ((c : ℤ) - 1))))]
      linarith
    have h3 : (c : ℤ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxc 3
    have : ((c ^ 3 - k ^ 2 : ℕ) : ℤ) ≤ v := by rw [e]; linarith
    exact_mod_cast this

theorem sq_eq (k s : ℕ) (h1 : k ^ 3 ≤ s ^ 2) (h2 : ((s : ℤ) - 1) ^ 2 < (k : ℤ) ^ 3) :
    minSquare k = s ^ 2 - k ^ 3 := by
  have e : ((s ^ 2 - k ^ 3 : ℕ) : ℤ) = (s : ℤ) ^ 2 - (k : ℤ) ^ 3 := by
    push_cast [Nat.cast_sub h1]
    ring
  unfold minSquare
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨s, e.symm⟩
  · refine le_csInf ⟨s ^ 2 - k ^ 3, s, e.symm⟩ ?_
    rintro v ⟨x, hx⟩
    have hv : (0 : ℤ) ≤ v := by positivity
    have hxs : (s : ℤ) ≤ |x| := by
      by_contra hlt
      rw [not_le] at hlt
      have hle : |x| ≤ (s : ℤ) - 1 := by omega
      have : x ^ 2 ≤ ((s : ℤ) - 1) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hle 2
      linarith
    have h3 : (s : ℤ) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (by positivity) hxs 2
    have : ((s ^ 2 - k ^ 3 : ℕ) : ℤ) ≤ v := by rw [e]; linarith
    exact_mod_cast this

end OMA.Sol_oeis_a070931_R1_H3

open OMA.S_oeis_a070931 OMA.Sol_oeis_a070931_R1_H3 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  intro k hk
  interval_cases k
  · simp [P]
  · simp only [P, cube_eq 1 1 (by norm_num) (by norm_num), sq_eq 1 1 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 2 2 (by norm_num) (by norm_num), sq_eq 2 3 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 3 3 (by norm_num) (by norm_num), sq_eq 3 6 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 4 3 (by norm_num) (by norm_num), sq_eq 4 8 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 5 3 (by norm_num) (by norm_num), sq_eq 5 12 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 6 4 (by norm_num) (by norm_num), sq_eq 6 15 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 7 4 (by norm_num) (by norm_num), sq_eq 7 19 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 8 4 (by norm_num) (by norm_num), sq_eq 8 23 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 9 5 (by norm_num) (by norm_num), sq_eq 9 27 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 10 5 (by norm_num) (by norm_num), sq_eq 10 32 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 11 5 (by norm_num) (by norm_num), sq_eq 11 37 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 12 6 (by norm_num) (by norm_num), sq_eq 12 42 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 13 6 (by norm_num) (by norm_num), sq_eq 13 47 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 14 6 (by norm_num) (by norm_num), sq_eq 14 53 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 15 7 (by norm_num) (by norm_num), sq_eq 15 59 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 16 7 (by norm_num) (by norm_num), sq_eq 16 64 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 17 7 (by norm_num) (by norm_num), sq_eq 17 71 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 18 7 (by norm_num) (by norm_num), sq_eq 18 77 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 19 8 (by norm_num) (by norm_num), sq_eq 19 83 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 20 8 (by norm_num) (by norm_num), sq_eq 20 90 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 21 8 (by norm_num) (by norm_num), sq_eq 21 97 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 22 8 (by norm_num) (by norm_num), sq_eq 22 104 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 23 9 (by norm_num) (by norm_num), sq_eq 23 111 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 24 9 (by norm_num) (by norm_num), sq_eq 24 118 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 25 9 (by norm_num) (by norm_num), sq_eq 25 125 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 26 9 (by norm_num) (by norm_num), sq_eq 26 133 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 27 9 (by norm_num) (by norm_num), sq_eq 27 141 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 28 10 (by norm_num) (by norm_num), sq_eq 28 149 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 29 10 (by norm_num) (by norm_num), sq_eq 29 157 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 30 10 (by norm_num) (by norm_num), sq_eq 30 165 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 31 10 (by norm_num) (by norm_num), sq_eq 31 173 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 32 11 (by norm_num) (by norm_num), sq_eq 32 182 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 33 11 (by norm_num) (by norm_num), sq_eq 33 190 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 34 11 (by norm_num) (by norm_num), sq_eq 34 199 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 35 11 (by norm_num) (by norm_num), sq_eq 35 208 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 36 11 (by norm_num) (by norm_num), sq_eq 36 216 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 37 12 (by norm_num) (by norm_num), sq_eq 37 226 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 38 12 (by norm_num) (by norm_num), sq_eq 38 235 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 39 12 (by norm_num) (by norm_num), sq_eq 39 244 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 40 12 (by norm_num) (by norm_num), sq_eq 40 253 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 41 12 (by norm_num) (by norm_num), sq_eq 41 263 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 42 13 (by norm_num) (by norm_num), sq_eq 42 273 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 43 13 (by norm_num) (by norm_num), sq_eq 43 282 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 44 13 (by norm_num) (by norm_num), sq_eq 44 292 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 45 13 (by norm_num) (by norm_num), sq_eq 45 302 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 46 13 (by norm_num) (by norm_num), sq_eq 46 312 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 47 14 (by norm_num) (by norm_num), sq_eq 47 323 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 48 14 (by norm_num) (by norm_num), sq_eq 48 333 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 49 14 (by norm_num) (by norm_num), sq_eq 49 343 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 50 14 (by norm_num) (by norm_num), sq_eq 50 354 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 51 14 (by norm_num) (by norm_num), sq_eq 51 365 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 52 14 (by norm_num) (by norm_num), sq_eq 52 375 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 53 15 (by norm_num) (by norm_num), sq_eq 53 386 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 54 15 (by norm_num) (by norm_num), sq_eq 54 397 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 55 15 (by norm_num) (by norm_num), sq_eq 55 408 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 56 15 (by norm_num) (by norm_num), sq_eq 56 420 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 57 15 (by norm_num) (by norm_num), sq_eq 57 431 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 58 15 (by norm_num) (by norm_num), sq_eq 58 442 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 59 16 (by norm_num) (by norm_num), sq_eq 59 454 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 60 16 (by norm_num) (by norm_num), sq_eq 60 465 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 61 16 (by norm_num) (by norm_num), sq_eq 61 477 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 62 16 (by norm_num) (by norm_num), sq_eq 62 489 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 63 16 (by norm_num) (by norm_num), sq_eq 63 501 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 64 16 (by norm_num) (by norm_num), sq_eq 64 512 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 65 17 (by norm_num) (by norm_num), sq_eq 65 525 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 66 17 (by norm_num) (by norm_num), sq_eq 66 537 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 67 17 (by norm_num) (by norm_num), sq_eq 67 549 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 68 17 (by norm_num) (by norm_num), sq_eq 68 561 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 69 17 (by norm_num) (by norm_num), sq_eq 69 574 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 70 17 (by norm_num) (by norm_num), sq_eq 70 586 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 71 18 (by norm_num) (by norm_num), sq_eq 71 599 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 72 18 (by norm_num) (by norm_num), sq_eq 72 611 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 73 18 (by norm_num) (by norm_num), sq_eq 73 624 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 74 18 (by norm_num) (by norm_num), sq_eq 74 637 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 75 18 (by norm_num) (by norm_num), sq_eq 75 650 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 76 18 (by norm_num) (by norm_num), sq_eq 76 663 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 77 19 (by norm_num) (by norm_num), sq_eq 77 676 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 78 19 (by norm_num) (by norm_num), sq_eq 78 689 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 79 19 (by norm_num) (by norm_num), sq_eq 79 703 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 80 19 (by norm_num) (by norm_num), sq_eq 80 716 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 81 19 (by norm_num) (by norm_num), sq_eq 81 729 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 82 19 (by norm_num) (by norm_num), sq_eq 82 743 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 83 20 (by norm_num) (by norm_num), sq_eq 83 757 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 84 20 (by norm_num) (by norm_num), sq_eq 84 770 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 85 20 (by norm_num) (by norm_num), sq_eq 85 784 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 86 20 (by norm_num) (by norm_num), sq_eq 86 798 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 87 20 (by norm_num) (by norm_num), sq_eq 87 812 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 88 20 (by norm_num) (by norm_num), sq_eq 88 826 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 89 20 (by norm_num) (by norm_num), sq_eq 89 840 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 90 21 (by norm_num) (by norm_num), sq_eq 90 854 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 91 21 (by norm_num) (by norm_num), sq_eq 91 869 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 92 21 (by norm_num) (by norm_num), sq_eq 92 883 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 93 21 (by norm_num) (by norm_num), sq_eq 93 897 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 94 21 (by norm_num) (by norm_num), sq_eq 94 912 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 95 21 (by norm_num) (by norm_num), sq_eq 95 926 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 96 21 (by norm_num) (by norm_num), sq_eq 96 941 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 97 22 (by norm_num) (by norm_num), sq_eq 97 956 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 98 22 (by norm_num) (by norm_num), sq_eq 98 971 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 99 22 (by norm_num) (by norm_num), sq_eq 99 986 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 100 22 (by norm_num) (by norm_num), sq_eq 100 1000 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 101 22 (by norm_num) (by norm_num), sq_eq 101 1016 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 102 22 (by norm_num) (by norm_num), sq_eq 102 1031 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 103 22 (by norm_num) (by norm_num), sq_eq 103 1046 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 104 23 (by norm_num) (by norm_num), sq_eq 104 1061 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 105 23 (by norm_num) (by norm_num), sq_eq 105 1076 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 106 23 (by norm_num) (by norm_num), sq_eq 106 1092 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 107 23 (by norm_num) (by norm_num), sq_eq 107 1107 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 108 23 (by norm_num) (by norm_num), sq_eq 108 1123 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 109 23 (by norm_num) (by norm_num), sq_eq 109 1138 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 110 23 (by norm_num) (by norm_num), sq_eq 110 1154 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 111 24 (by norm_num) (by norm_num), sq_eq 111 1170 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 112 24 (by norm_num) (by norm_num), sq_eq 112 1186 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 113 24 (by norm_num) (by norm_num), sq_eq 113 1202 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 114 24 (by norm_num) (by norm_num), sq_eq 114 1218 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 115 24 (by norm_num) (by norm_num), sq_eq 115 1234 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 116 24 (by norm_num) (by norm_num), sq_eq 116 1250 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 117 24 (by norm_num) (by norm_num), sq_eq 117 1266 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 118 25 (by norm_num) (by norm_num), sq_eq 118 1282 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 119 25 (by norm_num) (by norm_num), sq_eq 119 1299 (by norm_num) (by norm_num)]
    norm_num
  · simp only [P, cube_eq 120 25 (by norm_num) (by norm_num), sq_eq 120 1315 (by norm_num) (by norm_num)]
    norm_num
