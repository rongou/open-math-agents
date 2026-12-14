import OMAStatements.S_oeis_a180638
import Mathlib
-- Credit: @pankajarm

namespace OMA.X180638
open OMA.S_oeis_a180638

lemma lo (Z : ℕ) (a : ℝ) (ha : 0 ≤ a) (h : a ^ 3 ≤ (Z : ℝ)) : a ≤ (Z : ℝ) ^ (1 / 3 : ℝ) := by
  have e : (a ^ 3) ^ (1 / 3 : ℝ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  calc a = (a ^ 3) ^ (1 / 3 : ℝ) := e.symm
    _ ≤ (Z : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

lemma hi (Z : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : (Z : ℝ) < b ^ 3) : (Z : ℝ) ^ (1 / 3 : ℝ) < b := by
  have e : (b ^ 3) ^ (1 / 3 : ℝ) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  calc (Z : ℝ) ^ (1 / 3 : ℝ) < (b ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) h (by norm_num)
    _ = b := e

lemma key (Z : ℕ) (k : ℤ) (a b : ℝ) (ha : 0 ≤ a) (h1 : a ^ 3 ≤ (Z : ℝ)) (h2 : (Z : ℝ) < b ^ 3)
    (h3 : (k : ℝ) ≤ 1.22 * Z + 3.1 * a) (h4 : 1.22 * Z + 3.1 * b ≤ (k : ℝ) + 1) : bound Z = k := by
  have hb : 0 ≤ b := by nlinarith [sq_nonneg b, sq_nonneg a, pow_two_nonneg (b - a)]
  have l := lo Z a ha h1
  have u := hi Z b hb h2
  unfold bound
  rw [Int.floor_eq_iff]
  constructor <;> linarith

end OMA.X180638

open OMA.S_oeis_a180638 OMA.X180638 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  have h1 : bound 1 = 4 := key 1 4 (1/1) (1001/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : bound 2 = 6 := key 2 6 (1259/1000) (63/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : bound 3 = 8 := key 3 8 (721/500) (1443/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : bound 4 = 9 := key 4 9 (1587/1000) (397/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : bound 5 = 11 := key 5 11 (1709/1000) (171/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : bound 6 = 12 := key 6 12 (1817/1000) (909/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : bound 7 = 14 := key 7 14 (239/125) (1913/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : bound 8 = 15 := key 8 15 (2/1) (2001/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : bound 9 = 17 := key 9 17 (52/25) (2081/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : bound 10 = 18 := key 10 18 (1077/500) (431/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : bound 11 = 20 := key 11 20 (2223/1000) (278/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : bound 12 = 21 := key 12 21 (2289/1000) (229/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : bound 13 = 23 := key 13 23 (2351/1000) (294/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : bound 14 = 24 := key 14 24 (241/100) (2411/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : bound 15 = 25 := key 15 25 (1233/500) (2467/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : bound 16 = 27 := key 16 27 (2519/1000) (63/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : bound 17 = 28 := key 17 28 (2571/1000) (643/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : bound 18 = 30 := key 18 30 (131/50) (2621/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : bound 19 = 31 := key 19 31 (667/250) (2669/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : bound 20 = 32 := key 20 32 (1357/500) (543/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : bound 21 = 34 := key 21 34 (1379/500) (2759/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : bound 22 = 35 := key 22 35 (1401/500) (2803/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : bound 23 = 36 := key 23 36 (2843/1000) (711/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : bound 24 = 38 := key 24 38 (721/250) (577/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : bound 25 = 39 := key 25 39 (731/250) (117/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : bound 26 = 40 := key 26 40 (1481/500) (2963/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : bound 27 = 42 := key 27 42 (3/1) (3001/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : bound 28 = 43 := key 28 43 (759/250) (3037/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : bound 29 = 44 := key 29 44 (384/125) (3073/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : bound 30 = 46 := key 30 46 (3107/1000) (777/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : bound 31 = 47 := key 31 47 (3141/1000) (1571/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : bound 32 = 48 := key 32 48 (1587/500) (127/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 : bound 33 = 50 := key 33 50 (3207/1000) (401/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h34 : bound 34 = 51 := key 34 51 (3239/1000) (81/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 : bound 35 = 52 := key 35 52 (3271/1000) (409/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 : bound 36 = 54 := key 36 54 (3301/1000) (1651/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 : bound 37 = 55 := key 37 55 (833/250) (3333/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 : bound 38 = 56 := key 38 56 (3361/1000) (1681/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h39 : bound 39 = 58 := key 39 58 (3391/1000) (424/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 : bound 40 = 59 := key 40 59 (3419/1000) (171/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 : bound 41 = 60 := key 41 60 (431/125) (3449/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 : bound 42 = 62 := key 42 62 (869/250) (3477/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 : bound 43 = 63 := key 43 63 (3503/1000) (438/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 : bound 44 = 64 := key 44 64 (353/100) (3531/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h45 : bound 45 = 65 := key 45 65 (889/250) (3557/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 : bound 46 = 67 := key 46 67 (3583/1000) (448/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 : bound 47 = 68 := key 47 68 (451/125) (3609/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h48 : bound 48 = 69 := key 48 69 (1817/500) (727/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 : bound 49 = 71 := key 49 71 (3659/1000) (183/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 : bound 50 = 72 := key 50 72 (921/250) (737/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 : bound 51 = 73 := key 51 73 (927/250) (3709/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h52 : bound 52 = 75 := key 52 75 (933/250) (3733/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 : bound 53 = 76 := key 53 76 (939/250) (3757/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 : bound 54 = 77 := key 54 77 (3779/1000) (189/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 : bound 55 = 78 := key 55 78 (1901/500) (3803/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h56 : bound 56 = 80 := key 56 80 (153/40) (1913/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 : bound 57 = 81 := key 57 81 (481/125) (3849/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 : bound 58 = 82 := key 58 82 (387/100) (3871/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 : bound 59 = 84 := key 59 84 (973/250) (3893/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h60 : bound 60 = 85 := key 60 85 (1957/500) (783/200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 : bound 61 = 86 := key 61 86 (492/125) (3937/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 : bound 62 = 87 := key 62 87 (3957/1000) (1979/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h63 : bound 63 = 89 := key 63 89 (3979/1000) (199/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 : bound 64 = 90 := key 64 90 (4/1) (4001/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 : bound 65 = 91 := key 65 91 (201/50) (4021/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h66 : bound 66 = 93 := key 66 93 (4041/1000) (2021/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h67 : bound 67 = 94 := key 67 94 (4061/1000) (2031/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h68 : bound 68 = 95 := key 68 95 (4081/1000) (2041/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 : bound 69 = 96 := key 69 96 (4101/1000) (2051/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 : bound 70 = 98 := key 70 98 (4121/1000) (2061/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 : bound 71 = 99 := key 71 99 (207/50) (4141/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h72 : bound 72 = 100 := key 72 100 (104/25) (4161/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 : bound 73 = 102 := key 73 102 (4179/1000) (209/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73⟩

