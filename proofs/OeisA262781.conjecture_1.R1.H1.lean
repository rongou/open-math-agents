import OMAReductions.R_OeisA262781_conjecture_1_R1

-- Step OeisA262781.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA262781.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A262781.key (n x y z u v : ℕ) (hx : x ≤ n := by norm_num) (hy1 : 1 ≤ y := by norm_num) (hyz : y ≤ z := by norm_num) (hz : z ≤ n := by norm_num)
    (hp : y.Prime ∨ z.Prime := by norm_num) (hu : (y ^ 2).totient = u := by decide) (hv : (z ^ 2).totient = v := by decide)
    (hs : x ^ 2 + u + v = n := by norm_num) : 0 < OeisA262781.a n := by
  unfold OeisA262781.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.2 (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_Ico.2 ⟨hy1, by omega⟩, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨z, Finset.mem_Ico.2 ⟨hyz, by omega⟩, ?_⟩
  rw [if_pos ⟨hp, by rw [hu, hv]; exact hs⟩]
  norm_num

open OMA.A262781

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA262781_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact key 7 2 1 2 1 2
  · exact key 8 2 2 2 2 2
  · exact key 9 1 2 3 2 6
  · exact key 10 0 2 4 2 8
  · exact key 11 2 1 3 1 6
  · exact key 12 3 1 2 1 2
  · exact key 13 3 2 2 2 2
  · exact key 14 2 2 4 2 8
  · exact key 15 1 3 4 6 8
  · exact key 16 3 1 3 1 6
  · exact key 17 3 2 3 2 6
  · exact key 18 2 3 4 6 8
  · exact key 19 4 1 2 1 2
  · exact key 20 4 2 2 2 2
  · exact key 21 3 3 3 6 6
  · exact key 22 1 1 5 1 20
  · exact key 23 4 1 3 1 6
  · exact key 24 4 2 3 2 6
  · exact key 25 2 1 5 1 20
  · exact key 26 4 2 4 2 8
  · exact key 27 1 3 5 6 20
  · exact key 28 5 1 2 1 2
  · exact key 29 5 2 2 2 2
  · exact key 30 4 3 4 6 8
  · exact key 31 3 2 5 2 20
  · exact key 32 5 1 3 1 6
  · exact key 33 5 2 3 2 6
  · exact key 34 4 3 6 6 12
  · exact key 35 5 2 4 2 8
  · exact key 36 2 5 6 20 12
  · exact key 37 5 3 3 6 6
  · exact key 38 4 2 5 2 20
  · exact key 39 6 1 2 1 2
  · exact key 40 6 2 2 2 2
  · exact key 41 1 5 5 20 20
  · exact key 42 4 3 5 6 20
  · exact key 43 6 1 3 1 6
  · exact key 44 6 2 3 2 6
  · exact key 45 1 2 7 2 42
  · exact key 46 6 2 4 2 8
  · exact key 47 5 2 5 2 20
  · exact key 48 6 3 3 6 6
  · exact key 49 3 5 5 20 20
  · exact key 50 6 3 4 6 8
  · exact key 51 5 3 5 6 20
  · exact key 52 7 1 2 1 2
  · exact key 53 7 2 2 2 2
  · exact key 54 6 3 6 6 12
  · exact key 55 1 6 7 12 42
  · exact key 56 7 1 3 1 6
  · exact key 57 7 2 3 2 6
  · exact key 58 6 2 5 2 20
  · exact key 59 7 2 4 2 8
  · exact key 60 4 2 7 2 42
  · exact key 61 7 3 3 6 6
  · exact key 62 6 3 5 6 20
  · exact key 63 7 3 4 6 8
  · exact key 64 6 4 5 8 20
  · exact key 65 5 5 5 20 20
  · exact key 66 4 4 7 8 42
  · exact key 67 8 1 2 1 2
  · exact key 68 8 2 2 2 2
  · exact key 69 5 2 7 2 42
  · exact key 70 7 1 5 1 20
  · exact key 71 8 1 3 1 6
  · exact key 72 8 2 3 2 6
  · exact key 73 5 3 7 6 42
  · exact key 74 8 2 4 2 8
  · exact key 75 7 3 5 6 20
  · exact key 76 8 3 3 6 6
  · exact key 77 7 4 5 8 20
  · exact key 78 8 3 4 6 8
  · exact key 79 6 1 7 1 42
  · exact key 80 6 2 7 2 42
  · exact key 81 7 5 6 20 12
  · exact key 82 8 3 6 6 12
  · exact key 83 7 2 8 2 32
  · exact key 84 9 1 2 1 2
  · exact key 85 9 2 2 2 2
  · exact key 86 8 2 5 2 20
  · exact key 87 5 5 7 20 42
  · exact key 88 9 1 3 1 6
  · exact key 89 9 2 3 2 6
  · exact key 90 8 3 5 6 20
  · exact key 91 9 2 4 2 8
  · exact key 92 8 4 5 8 20
  · exact key 93 9 3 3 6 6
  · exact key 94 2 7 12 42 48
  · exact key 95 9 3 4 6 8
  · exact key 96 8 5 6 20 12
  · exact key 97 7 3 7 6 42
  · exact key 98 6 5 7 20 42
  · exact key 99 9 3 6 6 12
  · exact key 100 4 7 7 42 42
  · exact key 101 7 5 8 20 32
  · exact key 102 9 1 5 1 20
  · exact key 103 10 1 2 1 2
  · exact key 104 10 2 2 2 2
  · exact key 105 7 2 9 2 54
  · exact key 106 8 2 10 2 40
  · exact key 107 10 1 3 1 6
  · exact key 108 10 2 3 2 6
  · exact key 109 9 4 5 8 20
  · exact key 110 10 2 4 2 8
  · exact key 111 7 5 7 20 42
  · exact key 112 10 3 3 6 6
  · exact key 113 9 5 6 20 12
  · exact key 114 10 3 4 6 8
  · exact key 115 9 2 8 2 32
  · exact key 116 8 5 8 20 32
  · exact key 117 1 3 11 6 110
  · exact key 118 10 3 6 6 12
  · exact key 119 9 3 8 6 32
  · exact key 120 6 7 7 42 42
  · exact key 121 10 1 5 1 20
  · exact key 122 10 2 5 2 20
  · exact key 123 7 7 8 42 32
  · exact key 124 11 1 2 1 2
  · exact key 125 11 2 2 2 2
  · exact key 126 10 3 5 6 20
  · exact key 127 9 3 10 6 40
  · exact key 128 11 1 3 1 6
  · exact key 129 11 2 3 2 6
  · exact key 130 0 5 11 20 110
  · exact key 131 11 2 4 2 8
  · exact key 132 10 5 6 20 12
  · exact key 133 11 3 3 6 6
  · exact key 134 10 2 8 2 32
  · exact key 135 11 3 4 6 8
  · exact key 136 5 1 11 1 110
  · exact key 137 9 2 9 2 54
  · exact key 138 10 3 8 6 32
  · exact key 139 11 3 6 6 12
  · exact key 140 10 5 5 20 20
  · exact key 141 9 3 9 6 54
  · exact key 142 11 1 5 1 20
  · exact key 143 11 2 5 2 20
  · exact key 144 10 2 7 2 42
  · exact key 145 7 7 9 42 54
  · exact key 146 10 3 10 6 40
  · exact key 147 12 1 2 1 2
  · exact key 148 12 2 2 2 2
  · exact key 149 11 4 5 8 20
  · exact key 150 10 4 7 8 42
