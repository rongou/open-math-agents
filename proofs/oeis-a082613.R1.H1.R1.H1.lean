import OMAReductions.R_oeis_a082613_R1_H1_R1

/-! Step oeis-a082613.R1.H1.R1.H1: for exponents 29 through 40, no palindromic multiple of 3^n
lies below the least palindromic multiple of 2^n. The witnesses are the values already listed in
reduction oeis-a082613.R1 (from the b-file of Chai Wah Wu and Giovanni Resta,
https://oeis.org/A082613/b082613.txt). For each n every multiple 3^n * j below the witness is
checked to be no palindrome by kernel evaluation, in chunks of at most 1000 values of j. -/

namespace OMAW_a082613_h1

open OMA.S_oeis_a082613

private theorem of_all {n y a L j : ℕ}
    (h : (List.range' a L).all (fun j => j == 0 || decide (y ≤ 3^n * j) ||
      !((Nat.digits 10 (3^n * j)).reverse == Nat.digits 10 (3^n * j))) = true)
    (ha : a ≤ j) (hb : j < a + L) (hj : 0 < j) (hy : 3^n * j < y) :
    ¬ IsDecimalPalindrome (3^n * j) := by
  have hm := List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨ha, hb⟩)
  unfold IsDecimalPalindrome
  intro hp
  simp [hp, Nat.pos_iff_ne_zero.mp hj, not_le.mpr hy] at hm

set_option maxRecDepth 100000 in
private theorem chk29_0 : (List.range' 0 927).all (fun j => j == 0 || decide (63556806860865536 ≤ 3^29 * j) ||
    !((Nat.digits 10 (3^29 * j)).reverse == Nat.digits 10 (3^29 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk30_0 : (List.range' 0 309).all (fun j => j == 0 || decide (63556806860865536 ≤ 3^30 * j) ||
    !((Nat.digits 10 (3^30 * j)).reverse == Nat.digits 10 (3^30 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk31_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (840261068860162048 ≤ 3^31 * j) ||
    !((Nat.digits 10 (3^31 * j)).reverse == Nat.digits 10 (3^31 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk31_1 : (List.range' 1000 361).all (fun j => j == 0 || decide (840261068860162048 ≤ 3^31 * j) ||
    !((Nat.digits 10 (3^31 * j)).reverse == Nat.digits 10 (3^31 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk32_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (4870324782874230784 ≤ 3^32 * j) ||
    !((Nat.digits 10 (3^32 * j)).reverse == Nat.digits 10 (3^32 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk32_1 : (List.range' 1000 1000).all (fun j => j == 0 || decide (4870324782874230784 ≤ 3^32 * j) ||
    !((Nat.digits 10 (3^32 * j)).reverse == Nat.digits 10 (3^32 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk32_2 : (List.range' 2000 629).all (fun j => j == 0 || decide (4870324782874230784 ≤ 3^32 * j) ||
    !((Nat.digits 10 (3^32 * j)).reverse == Nat.digits 10 (3^32 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk33_0 : (List.range' 0 877).all (fun j => j == 0 || decide (4870324782874230784 ≤ 3^33 * j) ||
    !((Nat.digits 10 (3^33 * j)).reverse == Nat.digits 10 (3^33 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk34_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (80811365088056311808 ≤ 3^34 * j) ||
    !((Nat.digits 10 (3^34 * j)).reverse == Nat.digits 10 (3^34 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk34_1 : (List.range' 1000 1000).all (fun j => j == 0 || decide (80811365088056311808 ≤ 3^34 * j) ||
    !((Nat.digits 10 (3^34 * j)).reverse == Nat.digits 10 (3^34 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk34_2 : (List.range' 2000 1000).all (fun j => j == 0 || decide (80811365088056311808 ≤ 3^34 * j) ||
    !((Nat.digits 10 (3^34 * j)).reverse == Nat.digits 10 (3^34 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk34_3 : (List.range' 3000 1000).all (fun j => j == 0 || decide (80811365088056311808 ≤ 3^34 * j) ||
    !((Nat.digits 10 (3^34 * j)).reverse == Nat.digits 10 (3^34 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk34_4 : (List.range' 4000 846).all (fun j => j == 0 || decide (80811365088056311808 ≤ 3^34 * j) ||
    !((Nat.digits 10 (3^34 * j)).reverse == Nat.digits 10 (3^34 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk35_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^35 * j) ||
    !((Nat.digits 10 (3^35 * j)).reverse == Nat.digits 10 (3^35 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk35_1 : (List.range' 1000 1000).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^35 * j) ||
    !((Nat.digits 10 (3^35 * j)).reverse == Nat.digits 10 (3^35 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk35_2 : (List.range' 2000 1000).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^35 * j) ||
    !((Nat.digits 10 (3^35 * j)).reverse == Nat.digits 10 (3^35 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk35_3 : (List.range' 3000 1000).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^35 * j) ||
    !((Nat.digits 10 (3^35 * j)).reverse == Nat.digits 10 (3^35 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk35_4 : (List.range' 4000 387).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^35 * j) ||
    !((Nat.digits 10 (3^35 * j)).reverse == Nat.digits 10 (3^35 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk36_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^36 * j) ||
    !((Nat.digits 10 (3^36 * j)).reverse == Nat.digits 10 (3^36 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk36_1 : (List.range' 1000 463).all (fun j => j == 0 || decide (219473097999790374912 ≤ 3^36 * j) ||
    !((Nat.digits 10 (3^36 * j)).reverse == Nat.digits 10 (3^36 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk37_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (677150746919647051776 ≤ 3^37 * j) ||
    !((Nat.digits 10 (3^37 * j)).reverse == Nat.digits 10 (3^37 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk37_1 : (List.range' 1000 504).all (fun j => j == 0 || decide (677150746919647051776 ≤ 3^37 * j) ||
    !((Nat.digits 10 (3^37 * j)).reverse == Nat.digits 10 (3^37 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk38_0 : (List.range' 0 638).all (fun j => j == 0 || decide (861170800636008071168 ≤ 3^38 * j) ||
    !((Nat.digits 10 (3^38 * j)).reverse == Nat.digits 10 (3^38 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk39_0 : (List.range' 0 213).all (fun j => j == 0 || decide (861170800636008071168 ≤ 3^39 * j) ||
    !((Nat.digits 10 (3^39 * j)).reverse == Nat.digits 10 (3^39 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk40_0 : (List.range' 0 1000).all (fun j => j == 0 || decide (21753214173137141235712 ≤ 3^40 * j) ||
    !((Nat.digits 10 (3^40 * j)).reverse == Nat.digits 10 (3^40 * j))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem chk40_1 : (List.range' 1000 790).all (fun j => j == 0 || decide (21753214173137141235712 ≤ 3^40 * j) ||
    !((Nat.digits 10 (3^40 * j)).reverse == Nat.digits 10 (3^40 * j))) = true := by
  decide +kernel

private theorem case29 (j : ℕ) (hP : 0 < 3^29 * j) (hpal : IsDecimalPalindrome (3^29 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^29 ∣ y ∧ y ≤ 3^29 * j := by
  rcases le_or_gt 63556806860865536 (3^29 * j) with hle | hy
  · refine ⟨63556806860865536, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 927 := Nat.lt_of_mul_lt_mul_left (a := 3^29) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 927) by omega) with h
  · exact of_all chk29_0 h.1 h.2 hj hy hpal

private theorem case30 (j : ℕ) (hP : 0 < 3^30 * j) (hpal : IsDecimalPalindrome (3^30 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^30 ∣ y ∧ y ≤ 3^30 * j := by
  rcases le_or_gt 63556806860865536 (3^30 * j) with hle | hy
  · refine ⟨63556806860865536, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 309 := Nat.lt_of_mul_lt_mul_left (a := 3^30) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 309) by omega) with h
  · exact of_all chk30_0 h.1 h.2 hj hy hpal

private theorem case31 (j : ℕ) (hP : 0 < 3^31 * j) (hpal : IsDecimalPalindrome (3^31 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^31 ∣ y ∧ y ≤ 3^31 * j := by
  rcases le_or_gt 840261068860162048 (3^31 * j) with hle | hy
  · refine ⟨840261068860162048, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 1361 := Nat.lt_of_mul_lt_mul_left (a := 3^31) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 1361) by omega) with h0 | h1
  · exact of_all chk31_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk31_1 h1.1 h1.2 hj hy hpal

private theorem case32 (j : ℕ) (hP : 0 < 3^32 * j) (hpal : IsDecimalPalindrome (3^32 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^32 ∣ y ∧ y ≤ 3^32 * j := by
  rcases le_or_gt 4870324782874230784 (3^32 * j) with hle | hy
  · refine ⟨4870324782874230784, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 2629 := Nat.lt_of_mul_lt_mul_left (a := 3^32) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 2000) ∨ (2000 ≤ j ∧ j < 2629) by omega) with h0 | h1 | h2
  · exact of_all chk32_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk32_1 h1.1 h1.2 hj hy hpal
  · exact of_all chk32_2 h2.1 h2.2 hj hy hpal

private theorem case33 (j : ℕ) (hP : 0 < 3^33 * j) (hpal : IsDecimalPalindrome (3^33 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^33 ∣ y ∧ y ≤ 3^33 * j := by
  rcases le_or_gt 4870324782874230784 (3^33 * j) with hle | hy
  · refine ⟨4870324782874230784, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 877 := Nat.lt_of_mul_lt_mul_left (a := 3^33) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 877) by omega) with h
  · exact of_all chk33_0 h.1 h.2 hj hy hpal

private theorem case34 (j : ℕ) (hP : 0 < 3^34 * j) (hpal : IsDecimalPalindrome (3^34 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^34 ∣ y ∧ y ≤ 3^34 * j := by
  rcases le_or_gt 80811365088056311808 (3^34 * j) with hle | hy
  · refine ⟨80811365088056311808, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 4846 := Nat.lt_of_mul_lt_mul_left (a := 3^34) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 2000) ∨ (2000 ≤ j ∧ j < 3000) ∨ (3000 ≤ j ∧ j < 4000) ∨ (4000 ≤ j ∧ j < 4846) by omega) with h0 | h1 | h2 | h3 | h4
  · exact of_all chk34_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk34_1 h1.1 h1.2 hj hy hpal
  · exact of_all chk34_2 h2.1 h2.2 hj hy hpal
  · exact of_all chk34_3 h3.1 h3.2 hj hy hpal
  · exact of_all chk34_4 h4.1 h4.2 hj hy hpal

private theorem case35 (j : ℕ) (hP : 0 < 3^35 * j) (hpal : IsDecimalPalindrome (3^35 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^35 ∣ y ∧ y ≤ 3^35 * j := by
  rcases le_or_gt 219473097999790374912 (3^35 * j) with hle | hy
  · refine ⟨219473097999790374912, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 4387 := Nat.lt_of_mul_lt_mul_left (a := 3^35) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 2000) ∨ (2000 ≤ j ∧ j < 3000) ∨ (3000 ≤ j ∧ j < 4000) ∨ (4000 ≤ j ∧ j < 4387) by omega) with h0 | h1 | h2 | h3 | h4
  · exact of_all chk35_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk35_1 h1.1 h1.2 hj hy hpal
  · exact of_all chk35_2 h2.1 h2.2 hj hy hpal
  · exact of_all chk35_3 h3.1 h3.2 hj hy hpal
  · exact of_all chk35_4 h4.1 h4.2 hj hy hpal

private theorem case36 (j : ℕ) (hP : 0 < 3^36 * j) (hpal : IsDecimalPalindrome (3^36 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^36 ∣ y ∧ y ≤ 3^36 * j := by
  rcases le_or_gt 219473097999790374912 (3^36 * j) with hle | hy
  · refine ⟨219473097999790374912, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 1463 := Nat.lt_of_mul_lt_mul_left (a := 3^36) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 1463) by omega) with h0 | h1
  · exact of_all chk36_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk36_1 h1.1 h1.2 hj hy hpal

private theorem case37 (j : ℕ) (hP : 0 < 3^37 * j) (hpal : IsDecimalPalindrome (3^37 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^37 ∣ y ∧ y ≤ 3^37 * j := by
  rcases le_or_gt 677150746919647051776 (3^37 * j) with hle | hy
  · refine ⟨677150746919647051776, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 1504 := Nat.lt_of_mul_lt_mul_left (a := 3^37) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 1504) by omega) with h0 | h1
  · exact of_all chk37_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk37_1 h1.1 h1.2 hj hy hpal

private theorem case38 (j : ℕ) (hP : 0 < 3^38 * j) (hpal : IsDecimalPalindrome (3^38 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^38 ∣ y ∧ y ≤ 3^38 * j := by
  rcases le_or_gt 861170800636008071168 (3^38 * j) with hle | hy
  · refine ⟨861170800636008071168, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 638 := Nat.lt_of_mul_lt_mul_left (a := 3^38) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 638) by omega) with h
  · exact of_all chk38_0 h.1 h.2 hj hy hpal

private theorem case39 (j : ℕ) (hP : 0 < 3^39 * j) (hpal : IsDecimalPalindrome (3^39 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^39 ∣ y ∧ y ≤ 3^39 * j := by
  rcases le_or_gt 861170800636008071168 (3^39 * j) with hle | hy
  · refine ⟨861170800636008071168, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 213 := Nat.lt_of_mul_lt_mul_left (a := 3^39) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 213) by omega) with h
  · exact of_all chk39_0 h.1 h.2 hj hy hpal

private theorem case40 (j : ℕ) (hP : 0 < 3^40 * j) (hpal : IsDecimalPalindrome (3^40 * j)) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^40 ∣ y ∧ y ≤ 3^40 * j := by
  rcases le_or_gt 21753214173137141235712 (3^40 * j) with hle | hy
  · refine ⟨21753214173137141235712, by norm_num, ?_, Nat.dvd_of_mod_eq_zero (by norm_num), hle⟩
    unfold IsDecimalPalindrome
    decide +kernel
  exfalso
  have hj : 0 < j := Nat.pos_of_mul_pos_left hP
  have hjC : j < 1790 := Nat.lt_of_mul_lt_mul_left (a := 3^40) (hy.trans_le (by norm_num))
  rcases (show (0 ≤ j ∧ j < 1000) ∨ (1000 ≤ j ∧ j < 1790) by omega) with h0 | h1
  · exact of_all chk40_0 h0.1 h0.2 hj hy hpal
  · exact of_all chk40_1 h1.1 h1.2 hj hy hpal

end OMAW_a082613_h1

theorem OMA.solution : OMA.R_oeis_a082613_R1_H1_R1.H1 := by
  intro n P h28 h40 hP _ hpal hdiv
  obtain ⟨j, rfl⟩ := hdiv
  interval_cases n
  · exact OMAW_a082613_h1.case29 j hP hpal
  · exact OMAW_a082613_h1.case30 j hP hpal
  · exact OMAW_a082613_h1.case31 j hP hpal
  · exact OMAW_a082613_h1.case32 j hP hpal
  · exact OMAW_a082613_h1.case33 j hP hpal
  · exact OMAW_a082613_h1.case34 j hP hpal
  · exact OMAW_a082613_h1.case35 j hP hpal
  · exact OMAW_a082613_h1.case36 j hP hpal
  · exact OMAW_a082613_h1.case37 j hP hpal
  · exact OMAW_a082613_h1.case38 j hP hpal
  · exact OMAW_a082613_h1.case39 j hP hpal
  · exact OMAW_a082613_h1.case40 j hP hpal
