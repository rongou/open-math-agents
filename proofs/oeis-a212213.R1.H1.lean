import OMAReductions.R_oeis_a212213_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a212213_R1.H1 := by
  have q : ∀ n : ℕ, Nat.primeCounting n = Nat.count Nat.Prime (n + 1) := fun n => rfl
  have p0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
  have p1 : Nat.count Nat.Prime 1 = 0 := by
    rw [Nat.count_succ Nat.Prime 0, p0] <;> norm_num
  have p2 : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_succ Nat.Prime 1, p1] <;> norm_num
  have p3 : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_succ Nat.Prime 2, p2] <;> norm_num
  have p4 : Nat.count Nat.Prime 4 = 2 := by
    rw [Nat.count_succ Nat.Prime 3, p3] <;> norm_num
  have p5 : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_succ Nat.Prime 4, p4] <;> norm_num
  have p6 : Nat.count Nat.Prime 6 = 3 := by
    rw [Nat.count_succ Nat.Prime 5, p5] <;> norm_num
  have p7 : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_succ Nat.Prime 6, p6] <;> norm_num
  have p8 : Nat.count Nat.Prime 8 = 4 := by
    rw [Nat.count_succ Nat.Prime 7, p7] <;> norm_num
  have p9 : Nat.count Nat.Prime 9 = 4 := by
    rw [Nat.count_succ Nat.Prime 8, p8] <;> norm_num
  have p10 : Nat.count Nat.Prime 10 = 4 := by
    rw [Nat.count_succ Nat.Prime 9, p9] <;> norm_num
  have p11 : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_succ Nat.Prime 10, p10] <;> norm_num
  have p12 : Nat.count Nat.Prime 12 = 5 := by
    rw [Nat.count_succ Nat.Prime 11, p11] <;> norm_num
  have p13 : Nat.count Nat.Prime 13 = 5 := by
    rw [Nat.count_succ Nat.Prime 12, p12] <;> norm_num
  have p14 : Nat.count Nat.Prime 14 = 6 := by
    rw [Nat.count_succ Nat.Prime 13, p13] <;> norm_num
  have p15 : Nat.count Nat.Prime 15 = 6 := by
    rw [Nat.count_succ Nat.Prime 14, p14] <;> norm_num
  have p16 : Nat.count Nat.Prime 16 = 6 := by
    rw [Nat.count_succ Nat.Prime 15, p15] <;> norm_num
  have p17 : Nat.count Nat.Prime 17 = 6 := by
    rw [Nat.count_succ Nat.Prime 16, p16] <;> norm_num
  have p18 : Nat.count Nat.Prime 18 = 7 := by
    rw [Nat.count_succ Nat.Prime 17, p17] <;> norm_num
  have p19 : Nat.count Nat.Prime 19 = 7 := by
    rw [Nat.count_succ Nat.Prime 18, p18] <;> norm_num
  have p20 : Nat.count Nat.Prime 20 = 8 := by
    rw [Nat.count_succ Nat.Prime 19, p19] <;> norm_num
  have p21 : Nat.count Nat.Prime 21 = 8 := by
    rw [Nat.count_succ Nat.Prime 20, p20] <;> norm_num
  have p22 : Nat.count Nat.Prime 22 = 8 := by
    rw [Nat.count_succ Nat.Prime 21, p21] <;> norm_num
  have p23 : Nat.count Nat.Prime 23 = 8 := by
    rw [Nat.count_succ Nat.Prime 22, p22] <;> norm_num
  have p24 : Nat.count Nat.Prime 24 = 9 := by
    rw [Nat.count_succ Nat.Prime 23, p23] <;> norm_num
  have p25 : Nat.count Nat.Prime 25 = 9 := by
    rw [Nat.count_succ Nat.Prime 24, p24] <;> norm_num
  have p26 : Nat.count Nat.Prime 26 = 9 := by
    rw [Nat.count_succ Nat.Prime 25, p25] <;> norm_num
  have p27 : Nat.count Nat.Prime 27 = 9 := by
    rw [Nat.count_succ Nat.Prime 26, p26] <;> norm_num
  have p28 : Nat.count Nat.Prime 28 = 9 := by
    rw [Nat.count_succ Nat.Prime 27, p27] <;> norm_num
  have p29 : Nat.count Nat.Prime 29 = 9 := by
    rw [Nat.count_succ Nat.Prime 28, p28] <;> norm_num
  have p30 : Nat.count Nat.Prime 30 = 10 := by
    rw [Nat.count_succ Nat.Prime 29, p29] <;> norm_num
  have p31 : Nat.count Nat.Prime 31 = 10 := by
    rw [Nat.count_succ Nat.Prime 30, p30] <;> norm_num
  have p32 : Nat.count Nat.Prime 32 = 11 := by
    rw [Nat.count_succ Nat.Prime 31, p31] <;> norm_num
  have p33 : Nat.count Nat.Prime 33 = 11 := by
    rw [Nat.count_succ Nat.Prime 32, p32] <;> norm_num
  have p34 : Nat.count Nat.Prime 34 = 11 := by
    rw [Nat.count_succ Nat.Prime 33, p33] <;> norm_num
  have p35 : Nat.count Nat.Prime 35 = 11 := by
    rw [Nat.count_succ Nat.Prime 34, p34] <;> norm_num
  have p36 : Nat.count Nat.Prime 36 = 11 := by
    rw [Nat.count_succ Nat.Prime 35, p35] <;> norm_num
  have p37 : Nat.count Nat.Prime 37 = 11 := by
    rw [Nat.count_succ Nat.Prime 36, p36] <;> norm_num
  have p38 : Nat.count Nat.Prime 38 = 12 := by
    rw [Nat.count_succ Nat.Prime 37, p37] <;> norm_num
  have p39 : Nat.count Nat.Prime 39 = 12 := by
    rw [Nat.count_succ Nat.Prime 38, p38] <;> norm_num
  have p40 : Nat.count Nat.Prime 40 = 12 := by
    rw [Nat.count_succ Nat.Prime 39, p39] <;> norm_num
  have p41 : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_succ Nat.Prime 40, p40] <;> norm_num
  have p42 : Nat.count Nat.Prime 42 = 13 := by
    rw [Nat.count_succ Nat.Prime 41, p41] <;> norm_num
  have p43 : Nat.count Nat.Prime 43 = 13 := by
    rw [Nat.count_succ Nat.Prime 42, p42] <;> norm_num
  have p44 : Nat.count Nat.Prime 44 = 14 := by
    rw [Nat.count_succ Nat.Prime 43, p43] <;> norm_num
  have p45 : Nat.count Nat.Prime 45 = 14 := by
    rw [Nat.count_succ Nat.Prime 44, p44] <;> norm_num
  have p46 : Nat.count Nat.Prime 46 = 14 := by
    rw [Nat.count_succ Nat.Prime 45, p45] <;> norm_num
  have p47 : Nat.count Nat.Prime 47 = 14 := by
    rw [Nat.count_succ Nat.Prime 46, p46] <;> norm_num
  have p48 : Nat.count Nat.Prime 48 = 15 := by
    rw [Nat.count_succ Nat.Prime 47, p47] <;> norm_num
  have p49 : Nat.count Nat.Prime 49 = 15 := by
    rw [Nat.count_succ Nat.Prime 48, p48] <;> norm_num
  have p50 : Nat.count Nat.Prime 50 = 15 := by
    rw [Nat.count_succ Nat.Prime 49, p49] <;> norm_num
  have p51 : Nat.count Nat.Prime 51 = 15 := by
    rw [Nat.count_succ Nat.Prime 50, p50] <;> norm_num
  have p52 : Nat.count Nat.Prime 52 = 15 := by
    rw [Nat.count_succ Nat.Prime 51, p51] <;> norm_num
  have p53 : Nat.count Nat.Prime 53 = 15 := by
    rw [Nat.count_succ Nat.Prime 52, p52] <;> norm_num
  have p54 : Nat.count Nat.Prime 54 = 16 := by
    rw [Nat.count_succ Nat.Prime 53, p53] <;> norm_num
  have p55 : Nat.count Nat.Prime 55 = 16 := by
    rw [Nat.count_succ Nat.Prime 54, p54] <;> norm_num
  have p56 : Nat.count Nat.Prime 56 = 16 := by
    rw [Nat.count_succ Nat.Prime 55, p55] <;> norm_num
  have p57 : Nat.count Nat.Prime 57 = 16 := by
    rw [Nat.count_succ Nat.Prime 56, p56] <;> norm_num
  have p58 : Nat.count Nat.Prime 58 = 16 := by
    rw [Nat.count_succ Nat.Prime 57, p57] <;> norm_num
  have p59 : Nat.count Nat.Prime 59 = 16 := by
    rw [Nat.count_succ Nat.Prime 58, p58] <;> norm_num
  have p60 : Nat.count Nat.Prime 60 = 17 := by
    rw [Nat.count_succ Nat.Prime 59, p59] <;> norm_num
  have p61 : Nat.count Nat.Prime 61 = 17 := by
    rw [Nat.count_succ Nat.Prime 60, p60] <;> norm_num
  intro x y hy hyx hx
  have hx2 : 2 ≤ x := by omega
  interval_cases x <;> interval_cases y <;>
    simp only [q, Nat.reduceAdd, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61] <;> omega
