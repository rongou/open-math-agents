import OMAReductions.R_oeis_a212211_R1
import Mathlib

lemma a212211_step (n m : ℕ) (h : m = n + 1) :
    Nat.primeCounting m = Nat.primeCounting n + if Nat.Prime m then 1 else 0 := by
  subst h
  first
  | exact Nat.count_succ _ _
  | simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

lemma a212211_pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero

lemma a212211_pc1 : Nat.primeCounting 1 = 0 := by
  rw [a212211_step 0 1 rfl, a212211_pc0] <;> norm_num

lemma a212211_pc2 : Nat.primeCounting 2 = 1 := by
  rw [a212211_step 1 2 rfl, a212211_pc1] <;> norm_num

lemma a212211_pc3 : Nat.primeCounting 3 = 2 := by
  rw [a212211_step 2 3 rfl, a212211_pc2] <;> norm_num

lemma a212211_pc4 : Nat.primeCounting 4 = 2 := by
  rw [a212211_step 3 4 rfl, a212211_pc3] <;> norm_num

lemma a212211_pc5 : Nat.primeCounting 5 = 3 := by
  rw [a212211_step 4 5 rfl, a212211_pc4] <;> norm_num

lemma a212211_pc6 : Nat.primeCounting 6 = 3 := by
  rw [a212211_step 5 6 rfl, a212211_pc5] <;> norm_num

lemma a212211_pc7 : Nat.primeCounting 7 = 4 := by
  rw [a212211_step 6 7 rfl, a212211_pc6] <;> norm_num

lemma a212211_pc8 : Nat.primeCounting 8 = 4 := by
  rw [a212211_step 7 8 rfl, a212211_pc7] <;> norm_num

lemma a212211_pc9 : Nat.primeCounting 9 = 4 := by
  rw [a212211_step 8 9 rfl, a212211_pc8] <;> norm_num

lemma a212211_pc10 : Nat.primeCounting 10 = 4 := by
  rw [a212211_step 9 10 rfl, a212211_pc9] <;> norm_num

lemma a212211_pc11 : Nat.primeCounting 11 = 5 := by
  rw [a212211_step 10 11 rfl, a212211_pc10] <;> norm_num

lemma a212211_pc12 : Nat.primeCounting 12 = 5 := by
  rw [a212211_step 11 12 rfl, a212211_pc11] <;> norm_num

lemma a212211_pc13 : Nat.primeCounting 13 = 6 := by
  rw [a212211_step 12 13 rfl, a212211_pc12] <;> norm_num

lemma a212211_pc14 : Nat.primeCounting 14 = 6 := by
  rw [a212211_step 13 14 rfl, a212211_pc13] <;> norm_num

lemma a212211_pc15 : Nat.primeCounting 15 = 6 := by
  rw [a212211_step 14 15 rfl, a212211_pc14] <;> norm_num

lemma a212211_pc16 : Nat.primeCounting 16 = 6 := by
  rw [a212211_step 15 16 rfl, a212211_pc15] <;> norm_num

lemma a212211_pc17 : Nat.primeCounting 17 = 7 := by
  rw [a212211_step 16 17 rfl, a212211_pc16] <;> norm_num

lemma a212211_pc18 : Nat.primeCounting 18 = 7 := by
  rw [a212211_step 17 18 rfl, a212211_pc17] <;> norm_num

lemma a212211_pc19 : Nat.primeCounting 19 = 8 := by
  rw [a212211_step 18 19 rfl, a212211_pc18] <;> norm_num

lemma a212211_pc20 : Nat.primeCounting 20 = 8 := by
  rw [a212211_step 19 20 rfl, a212211_pc19] <;> norm_num

lemma a212211_pc21 : Nat.primeCounting 21 = 8 := by
  rw [a212211_step 20 21 rfl, a212211_pc20] <;> norm_num

lemma a212211_pc22 : Nat.primeCounting 22 = 8 := by
  rw [a212211_step 21 22 rfl, a212211_pc21] <;> norm_num

lemma a212211_pc23 : Nat.primeCounting 23 = 9 := by
  rw [a212211_step 22 23 rfl, a212211_pc22] <;> norm_num

lemma a212211_pc24 : Nat.primeCounting 24 = 9 := by
  rw [a212211_step 23 24 rfl, a212211_pc23] <;> norm_num

lemma a212211_pc25 : Nat.primeCounting 25 = 9 := by
  rw [a212211_step 24 25 rfl, a212211_pc24] <;> norm_num

lemma a212211_pc26 : Nat.primeCounting 26 = 9 := by
  rw [a212211_step 25 26 rfl, a212211_pc25] <;> norm_num

lemma a212211_pc27 : Nat.primeCounting 27 = 9 := by
  rw [a212211_step 26 27 rfl, a212211_pc26] <;> norm_num

lemma a212211_pc28 : Nat.primeCounting 28 = 9 := by
  rw [a212211_step 27 28 rfl, a212211_pc27] <;> norm_num

lemma a212211_pc29 : Nat.primeCounting 29 = 10 := by
  rw [a212211_step 28 29 rfl, a212211_pc28] <;> norm_num

lemma a212211_pc30 : Nat.primeCounting 30 = 10 := by
  rw [a212211_step 29 30 rfl, a212211_pc29] <;> norm_num

lemma a212211_pc31 : Nat.primeCounting 31 = 11 := by
  rw [a212211_step 30 31 rfl, a212211_pc30] <;> norm_num

lemma a212211_pc32 : Nat.primeCounting 32 = 11 := by
  rw [a212211_step 31 32 rfl, a212211_pc31] <;> norm_num

lemma a212211_pc33 : Nat.primeCounting 33 = 11 := by
  rw [a212211_step 32 33 rfl, a212211_pc32] <;> norm_num

lemma a212211_pc34 : Nat.primeCounting 34 = 11 := by
  rw [a212211_step 33 34 rfl, a212211_pc33] <;> norm_num

lemma a212211_pc35 : Nat.primeCounting 35 = 11 := by
  rw [a212211_step 34 35 rfl, a212211_pc34] <;> norm_num

lemma a212211_pc36 : Nat.primeCounting 36 = 11 := by
  rw [a212211_step 35 36 rfl, a212211_pc35] <;> norm_num

lemma a212211_pc37 : Nat.primeCounting 37 = 12 := by
  rw [a212211_step 36 37 rfl, a212211_pc36] <;> norm_num

lemma a212211_pc38 : Nat.primeCounting 38 = 12 := by
  rw [a212211_step 37 38 rfl, a212211_pc37] <;> norm_num

lemma a212211_pc39 : Nat.primeCounting 39 = 12 := by
  rw [a212211_step 38 39 rfl, a212211_pc38] <;> norm_num

lemma a212211_pc40 : Nat.primeCounting 40 = 12 := by
  rw [a212211_step 39 40 rfl, a212211_pc39] <;> norm_num

lemma a212211_pc41 : Nat.primeCounting 41 = 13 := by
  rw [a212211_step 40 41 rfl, a212211_pc40] <;> norm_num

lemma a212211_pc42 : Nat.primeCounting 42 = 13 := by
  rw [a212211_step 41 42 rfl, a212211_pc41] <;> norm_num

lemma a212211_pc43 : Nat.primeCounting 43 = 14 := by
  rw [a212211_step 42 43 rfl, a212211_pc42] <;> norm_num

lemma a212211_pc44 : Nat.primeCounting 44 = 14 := by
  rw [a212211_step 43 44 rfl, a212211_pc43] <;> norm_num

lemma a212211_pc45 : Nat.primeCounting 45 = 14 := by
  rw [a212211_step 44 45 rfl, a212211_pc44] <;> norm_num

lemma a212211_pc46 : Nat.primeCounting 46 = 14 := by
  rw [a212211_step 45 46 rfl, a212211_pc45] <;> norm_num

lemma a212211_pc47 : Nat.primeCounting 47 = 15 := by
  rw [a212211_step 46 47 rfl, a212211_pc46] <;> norm_num

lemma a212211_pc48 : Nat.primeCounting 48 = 15 := by
  rw [a212211_step 47 48 rfl, a212211_pc47] <;> norm_num

lemma a212211_pc49 : Nat.primeCounting 49 = 15 := by
  rw [a212211_step 48 49 rfl, a212211_pc48] <;> norm_num

lemma a212211_pc50 : Nat.primeCounting 50 = 15 := by
  rw [a212211_step 49 50 rfl, a212211_pc49] <;> norm_num

lemma a212211_pc51 : Nat.primeCounting 51 = 15 := by
  rw [a212211_step 50 51 rfl, a212211_pc50] <;> norm_num

lemma a212211_pc52 : Nat.primeCounting 52 = 15 := by
  rw [a212211_step 51 52 rfl, a212211_pc51] <;> norm_num

lemma a212211_pc53 : Nat.primeCounting 53 = 16 := by
  rw [a212211_step 52 53 rfl, a212211_pc52] <;> norm_num

lemma a212211_pc54 : Nat.primeCounting 54 = 16 := by
  rw [a212211_step 53 54 rfl, a212211_pc53] <;> norm_num

lemma a212211_pc55 : Nat.primeCounting 55 = 16 := by
  rw [a212211_step 54 55 rfl, a212211_pc54] <;> norm_num

lemma a212211_pc56 : Nat.primeCounting 56 = 16 := by
  rw [a212211_step 55 56 rfl, a212211_pc55] <;> norm_num

lemma a212211_pc57 : Nat.primeCounting 57 = 16 := by
  rw [a212211_step 56 57 rfl, a212211_pc56] <;> norm_num

lemma a212211_pc58 : Nat.primeCounting 58 = 16 := by
  rw [a212211_step 57 58 rfl, a212211_pc57] <;> norm_num

lemma a212211_pc59 : Nat.primeCounting 59 = 17 := by
  rw [a212211_step 58 59 rfl, a212211_pc58] <;> norm_num

lemma a212211_pc60 : Nat.primeCounting 60 = 17 := by
  rw [a212211_step 59 60 rfl, a212211_pc59] <;> norm_num

def a212211_T : List ℕ := [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17]

lemma a212211_key (n : ℕ) (hn : n ≤ 60) : Nat.primeCounting n = a212211_T.getD n 0 := by
  interval_cases n <;> simp only [a212211_pc0, a212211_pc1, a212211_pc2, a212211_pc3, a212211_pc4, a212211_pc5, a212211_pc6, a212211_pc7, a212211_pc8, a212211_pc9, a212211_pc10, a212211_pc11, a212211_pc12, a212211_pc13, a212211_pc14, a212211_pc15, a212211_pc16, a212211_pc17, a212211_pc18, a212211_pc19, a212211_pc20, a212211_pc21, a212211_pc22, a212211_pc23, a212211_pc24, a212211_pc25, a212211_pc26, a212211_pc27, a212211_pc28, a212211_pc29, a212211_pc30, a212211_pc31, a212211_pc32, a212211_pc33, a212211_pc34, a212211_pc35, a212211_pc36, a212211_pc37, a212211_pc38, a212211_pc39, a212211_pc40, a212211_pc41, a212211_pc42, a212211_pc43, a212211_pc44, a212211_pc45, a212211_pc46, a212211_pc47, a212211_pc48, a212211_pc49, a212211_pc50, a212211_pc51, a212211_pc52, a212211_pc53, a212211_pc54, a212211_pc55, a212211_pc56, a212211_pc57, a212211_pc58, a212211_pc59, a212211_pc60] <;> first | rfl | decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma a212211_tab : ∀ a < 31, ∀ b < 31, 1 < b → b ≤ a →
    a212211_T.getD (a + b) 0 ≤ a212211_T.getD a 0 + a212211_T.getD b 0 := by
  decide

theorem OMA.solution : OMA.R_oeis_a212211_R1.H1 := by
  unfold OMA.R_oeis_a212211_R1.H1
  intro x y hy hyx hx
  rw [a212211_key (x + y) (by omega), a212211_key x (by omega), a212211_key y (by omega)]
  exact a212211_tab x (by omega) y (by omega) hy hyx
