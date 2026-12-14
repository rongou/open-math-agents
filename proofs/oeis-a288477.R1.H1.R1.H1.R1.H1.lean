import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1

-- Step oeis-a288477.R1.H1.R1.H1.R1.H1: finite block 4092 < m ≤ 16384 (presolved before the parent reduction merges; do not submit until oeis-a288477.R1.H1.R1.H1.R1 is on upstream main).
-- Credit: @dreadloop

theorem chunk0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 32) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4111
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4133
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4129
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4157
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4153
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 4229
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4177
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4219
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4201
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4229
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4241
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4253
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4261
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4273
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4289
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4297
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4339
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4327
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4337
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4349
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4357
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4373
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4397
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4397
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4409
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4421
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 4493
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4441
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4457
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4481
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4481
    norm_num

theorem chunk1 (j : ℕ) (h1 : 32 ≤ j) (h2 : j < 64) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4493
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4507
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4513
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 4651
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4567
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4549
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4561
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4603
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4591
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4597
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4639
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4621
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4637
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4649
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4657
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4673
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 4937
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 4723
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4721
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4721
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4729
    norm_num
  · refine ⟨12, by omega, ?_⟩
    rw [if_pos (by decide : ((12 : ℕ) % 2 = 0))]
    show Nat.Prime 8837
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4759
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 5021
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4783
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4789
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4801
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4813
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4831
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 5347
    norm_num
  · refine ⟨18, by omega, ?_⟩
    rw [if_pos (by decide : ((18 : ℕ) % 2 = 0))]
    show Nat.Prime 266993
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4861
    norm_num

theorem chunk2 (j : ℕ) (h1 : 64 ≤ j) (h2 : j < 96) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4877
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 4889
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4903
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4909
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 4937
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4933
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4951
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4957
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4969
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 4987
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 4993
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5009
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5021
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5059
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 5167
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5059
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5081
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5077
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5119
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5101
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5113
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 5189
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5153
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5153
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5167
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5179
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5189
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5197
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5209
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5227
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5233
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5261
    norm_num

theorem chunk3 (j : ℕ) (h1 : 96 ≤ j) (h2 : j < 128) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5261
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5273
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5281
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5297
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5309
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5323
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5333
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5347
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 5417
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5381
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5381
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5393
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5407
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5413
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5431
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5437
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5449
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5477
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5477
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5501
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5501
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 5573
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5521
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5563
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 5801
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5557
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5569
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5581
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5623
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 5669
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5623
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5659
    norm_num

theorem chunk4 (j : ℕ) (h1 : 128 ≤ j) (h2 : j < 160) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5641
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5653
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5669
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5683
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5689
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5701
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5717
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5741
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5737
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5749
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 5791
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5779
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5791
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5801
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5813
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5821
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5839
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5849
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5857
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5869
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5881
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5897
    norm_num
  · refine ⟨11, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((11 : ℕ) % 2 = 0))]
    show Nat.Prime 7951
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 5923
    norm_num
  · refine ⟨17, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((17 : ℕ) % 2 = 0))]
    show Nat.Prime 136999
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 6067
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 5953
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 5981
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 5981
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6053
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6007
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6029
    norm_num

theorem chunk5 (j : ℕ) (h1 : 160 ≤ j) (h2 : j < 192) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6029
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6037
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6053
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6067
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6073
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6089
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6101
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6113
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6121
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6133
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6151
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6163
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6173
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6197
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6197
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6211
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6217
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6229
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6247
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6257
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6269
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6277
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6353
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6301
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6317
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6329
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6337
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6353
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6361
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6373
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6389
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6397
    norm_num

theorem chunk6 (j : ℕ) (h1 : 192 ≤ j) (h2 : j < 224) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6473
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6421
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6449
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6449
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6473
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6469
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6481
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 6619
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6521
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6521
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6529
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6547
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6553
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6569
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6577
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 6619
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6607
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6619
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6689
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6637
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6653
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6661
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6673
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6689
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6701
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6709
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6737
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6733
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 6761
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6761
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6833
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6781
    norm_num

theorem chunk7 (j : ℕ) (h1 : 224 ≤ j) (h2 : j < 256) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6793
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 6869
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6823
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6829
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6841
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6857
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6869
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6883
    norm_num
  · refine ⟨26, by omega, ?_⟩
    rw [if_pos (by decide : ((26 : ℕ) % 2 = 0))]
    show Nat.Prime 67115753
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6907
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6917
    norm_num
  · refine ⟨10, by omega, ?_⟩
    rw [if_pos (by decide : ((10 : ℕ) % 2 = 0))]
    show Nat.Prime 7949
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 6967
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6949
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6961
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 6977
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 6991
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 6997
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7013
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7027
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7039
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 7109
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7057
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7069
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 7207
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7109
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7109
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7121
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7129
    norm_num
  · refine ⟨11, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((11 : ℕ) % 2 = 0))]
    show Nat.Prime 9187
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7159
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 7229
    norm_num

theorem chunk8 (j : ℕ) (h1 : 256 ≤ j) (h2 : j < 288) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7177
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7193
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7207
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7213
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7229
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7237
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7253
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 7517
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 7529
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 7349
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7297
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7309
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7321
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7333
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7349
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 7867
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7369
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 7411
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7393
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7411
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7417
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7433
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7457
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7457
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7481
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7477
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7489
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7507
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7517
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7529
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7537
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7549
    norm_num

theorem chunk9 (j : ℕ) (h1 : 288 ≤ j) (h2 : j < 320) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7561
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7573
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7589
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7603
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 7639
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7621
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7639
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7649
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7673
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7669
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7681
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7699
    norm_num
  · refine ⟨12, by omega, ?_⟩
    rw [if_pos (by decide : ((12 : ℕ) % 2 = 0))]
    show Nat.Prime 11801
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7717
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 7759
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7741
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7753
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 7829
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7793
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7789
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7817
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7817
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7829
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7841
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7853
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7867
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7873
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 7901
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7901
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 8419
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7927
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7933
    norm_num

theorem chunk10 (j : ℕ) (h1 : 320 ≤ j) (h2 : j < 352) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 7949
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 7963
    norm_num
  · refine ⟨21, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((21 : ℕ) % 2 = 0))]
    show Nat.Prime 2105119
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8011
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 7993
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8009
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8017
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8059
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 8167
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8053
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8069
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8081
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8089
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8101
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8117
    norm_num
  · refine ⟨14, by omega, ?_⟩
    rw [if_pos (by decide : ((14 : ℕ) % 2 = 0))]
    show Nat.Prime 24509
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8167
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8179
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8161
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8179
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8191
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 8707
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8209
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8221
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8233
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 8501
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8263
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8269
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8287
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8293
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8311
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8317
    norm_num

theorem chunk11 (j : ℕ) (h1 : 352 ≤ j) (h2 : j < 384) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8329
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 8467
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8353
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8369
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8377
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8389
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8431
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8419
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8429
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8443
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8513
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8461
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8537
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 8501
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8501
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8513
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8521
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8537
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8609
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8563
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8573
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8581
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8597
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8609
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8623
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8629
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8641
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 8669
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8669
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8677
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8689
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8707
    norm_num

theorem chunk12 (j : ℕ) (h1 : 384 ≤ j) (h2 : j < 416) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8713
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8731
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8737
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8753
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8761
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8779
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8849
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8803
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 8839
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8821
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8837
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8849
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8861
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8933
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8887
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8893
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 8969
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 8923
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8929
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 8941
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 8969
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 8969
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 9007
    norm_num
  · refine ⟨14, by omega, ?_⟩
    rw [if_pos (by decide : ((14 : ℕ) % 2 = 0))]
    show Nat.Prime 25373
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9001
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9013
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9029
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9041
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9049
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9067
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 9103
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9091
    norm_num

theorem chunk13 (j : ℕ) (h1 : 416 ≤ j) (h2 : j < 448) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9103
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9109
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9127
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9133
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9151
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9157
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9173
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9181
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9199
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9209
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9221
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 9293
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9241
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9257
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9281
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9277
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9293
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 9811
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9319
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9341
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9337
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9349
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9377
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9377
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9391
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9397
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9413
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9421
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9433
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9461
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9461
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9473
    norm_num

theorem chunk14 (j : ℕ) (h1 : 448 ≤ j) (h2 : j < 480) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9497
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9497
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9511
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9521
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9533
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9547
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 9679
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 9629
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 9833
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 9619
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9601
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9613
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9629
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9643
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9649
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9661
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9677
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9689
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9697
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 9739
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9721
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9733
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9749
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 9787
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9769
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9781
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 9857
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9811
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9817
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9829
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9857
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9857
    norm_num

theorem chunk15 (j : ℕ) (h1 : 480 ≤ j) (h2 : j < 512) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9871
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9883
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 10399
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9901
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 9929
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9929
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 9941
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9949
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 9967
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 9973
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 10111
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 10061
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10009
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10037
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10037
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10061
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10061
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10069
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 10111
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10093
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10111
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10133
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10133
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10141
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10159
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10169
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10177
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10193
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 10457
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 10243
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 10289
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10243
    norm_num

theorem chunk16 (j : ℕ) (h1 : 512 ≤ j) (h2 : j < 544) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10253
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10267
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10273
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10289
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10301
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10313
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10321
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10333
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 10601
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10357
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10369
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 10891
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10399
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 10531
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10433
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10429
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10457
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10453
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 10529
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10477
    norm_num
  · refine ⟨13, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((13 : ℕ) % 2 = 0))]
    show Nat.Prime 18679
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10501
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10513
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10529
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 10567
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 10613
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10567
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10589
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10589
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10597
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10613
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10627
    norm_num

theorem chunk17 (j : ℕ) (h1 : 544 ≤ j) (h2 : j < 576) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10639
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10651
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10657
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 10733
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10687
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10709
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10709
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10723
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10729
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 10771
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10753
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10771
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10781
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10789
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 10831
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 10939
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10831
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10837
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10853
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10861
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10889
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10889
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10903
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10909
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 10937
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10937
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10949
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10957
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 10973
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 10987
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 10993
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 11069
    norm_num

theorem chunk18 (j : ℕ) (h1 : 576 ≤ j) (h2 : j < 608) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11047
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11059
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11047
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11057
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11069
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11083
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11093
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11117
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11113
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11131
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 11393
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11149
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11161
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11173
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 11311
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11197
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11213
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11251
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11239
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11251
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11257
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11273
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11287
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11299
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11311
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11317
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11329
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 11467
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11353
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11369
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11383
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11393
    norm_num

theorem chunk19 (j : ℕ) (h1 : 608 ≤ j) (h2 : j < 640) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 11527
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11443
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 11489
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11437
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 11959
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11467
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11489
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11489
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11497
    norm_num
  · refine ⟨13, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((13 : ℕ) % 2 = 0))]
    show Nat.Prime 19699
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11527
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11549
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11549
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11587
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 11633
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11587
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11593
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11621
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11617
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11633
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11657
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11657
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11681
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11677
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11689
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11701
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11717
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11731
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11743
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 11779
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 11777
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11777
    norm_num

theorem chunk20 (j : ℕ) (h1 : 640 ≤ j) (h2 : j < 672) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11789
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11801
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11813
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11821
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11833
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 11909
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11863
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 11933
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11887
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11897
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11909
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 11923
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11933
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11941
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 11953
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11969
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 11981
    norm_num
  · refine ⟨25, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((25 : ℕ) % 2 = 0))]
    show Nat.Prime 33566419
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12007
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 12043
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12041
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12037
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12049
    norm_num
  · refine ⟨11, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((11 : ℕ) % 2 = 0))]
    show Nat.Prime 14107
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12073
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12101
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12097
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12109
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 12377
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12149
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12149
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12157
    norm_num

theorem chunk21 (j : ℕ) (h1 : 672 ≤ j) (h2 : j < 704) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨13, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((13 : ℕ) % 2 = 0))]
    show Nat.Prime 20359
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12197
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12197
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12211
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 12281
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 12739
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12241
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12253
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12269
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12277
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12289
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12301
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12329
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12329
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12343
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 12379
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12377
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12373
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12391
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12401
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12409
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12421
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12433
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12451
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12457
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12473
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12487
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12497
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12511
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12517
    norm_num
  · refine ⟨10, by omega, ?_⟩
    rw [if_pos (by decide : ((10 : ℕ) % 2 = 0))]
    show Nat.Prime 13553
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12541
    norm_num

theorem chunk22 (j : ℕ) (h1 : 704 ≤ j) (h2 : j < 736) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12553
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12569
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12577
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12589
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12601
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12613
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12641
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12637
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12653
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 12917
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12689
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12689
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12697
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12713
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12721
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12739
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 12809
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12757
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 12799
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12781
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12799
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12809
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12821
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12829
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12841
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12853
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 13121
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12893
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12889
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12907
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12917
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 12941
    norm_num

theorem chunk23 (j : ℕ) (h1 : 736 ≤ j) (h2 : j < 768) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12941
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 12953
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 12967
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 12973
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13001
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13001
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13009
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13037
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13033
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13049
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13063
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13099
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 13337
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13093
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13109
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13121
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13159
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13147
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13159
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13171
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13177
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13219
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13229
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13241
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13249
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13267
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 13337
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13291
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13297
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13309
    norm_num

theorem chunk24 (j : ℕ) (h1 : 768 ≤ j) (h2 : j < 800) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13327
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13337
    norm_num
  · refine ⟨10, by omega, ?_⟩
    rw [if_pos (by decide : ((10 : ℕ) % 2 = 0))]
    show Nat.Prime 14369
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 13421
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13399
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13381
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13397
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13411
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13417
    norm_num
  · refine ⟨18, by omega, ?_⟩
    rw [if_pos (by decide : ((18 : ℕ) % 2 = 0))]
    show Nat.Prime 275573
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13441
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13457
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13469
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13477
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 13553
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 13627
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13513
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 13781
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13537
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13553
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13567
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13577
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13591
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13597
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13613
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13627
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13633
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13649
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13687
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13669
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13681
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13693
    norm_num

theorem chunk25 (j : ℕ) (h1 : 800 ≤ j) (h2 : j < 832) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13709
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13721
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13729
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13757
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13757
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13781
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13781
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13789
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13807
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13829
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13829
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13841
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13879
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13877
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13873
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13901
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13901
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13913
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13921
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 13933
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14009
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 13963
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 13999
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 13997
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 13997
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14009
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14033
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14029
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14057
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14057
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14071
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14081
    norm_num

theorem chunk26 (j : ℕ) (h1 : 832 ≤ j) (h2 : j < 864) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14153
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14107
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 14143
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 14251
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14143
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14149
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14177
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14173
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14249
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14197
    norm_num
  · refine ⟨10, by omega, ?_⟩
    rw [if_pos (by decide : ((10 : ℕ) % 2 = 0))]
    show Nat.Prime 15233
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14221
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14249
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14249
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14321
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 14779
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14281
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14293
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14321
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14321
    norm_num
  · refine ⟨14, by omega, ?_⟩
    rw [if_pos (by decide : ((14 : ℕ) % 2 = 0))]
    show Nat.Prime 30713
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14341
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14369
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14369
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 14407
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14389
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14401
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14419
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14431
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14437
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14449
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14461
    norm_num

theorem chunk27 (j : ℕ) (h1 : 864 ≤ j) (h2 : j < 896) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14479
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14489
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14503
    norm_num
  · refine ⟨13, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((13 : ℕ) % 2 = 0))]
    show Nat.Prime 22699
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14537
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14533
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14549
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14557
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14633
    norm_num
  · refine ⟨9, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((9 : ℕ) % 2 = 0))]
    show Nat.Prime 15091
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14593
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14621
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14621
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14629
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14657
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14653
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14669
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14683
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14753
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 14717
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14713
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14731
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14737
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14753
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14767
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14779
    norm_num
  · refine ⟨10, by omega, ?_⟩
    rw [if_pos (by decide : ((10 : ℕ) % 2 = 0))]
    show Nat.Prime 15809
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14797
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14813
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14821
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14897
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14851
    norm_num

theorem chunk28 (j : ℕ) (h1 : 896 ≤ j) (h2 : j < 928) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 14887
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14869
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14887
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14897
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 14969
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14923
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 14929
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14947
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14957
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 14969
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 14983
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 15053
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 15017
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15013
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15031
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 15053
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15053
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15061
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15073
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15091
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15101
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15139
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15121
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15137
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15149
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15161
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15173
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15187
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15193
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 15269
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15233
    norm_num

theorem chunk29 (j : ℕ) (h1 : 928 ≤ j) (h2 : j < 960) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15241
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15259
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15269
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15277
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15289
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15307
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15313
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15329
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 15401
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15349
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15361
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15373
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15391
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15401
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15413
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15427
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15439
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15451
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15461
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15473
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 15497
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15493
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15511
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 15581
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15559
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15541
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15559
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15569
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15581
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15619
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15601
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15619
    norm_num

theorem chunk30 (j : ℕ) (h1 : 960 ≤ j) (h2 : j < 992) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15629
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15641
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15649
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15661
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15679
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 15749
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15727
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15739
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15727
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15733
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15749
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15761
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15773
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15787
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15797
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 15809
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15817
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15859
    norm_num
  · refine ⟨8, by omega, ?_⟩
    rw [if_pos (by decide : ((8 : ℕ) % 2 = 0))]
    show Nat.Prime 16097
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15859
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 15881
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15877
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15889
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15901
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15913
    norm_num
  · refine ⟨11, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((11 : ℕ) % 2 = 0))]
    show Nat.Prime 17971
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15937
    norm_num
  · refine ⟨22, by omega, ?_⟩
    rw [if_pos (by decide : ((22 : ℕ) % 2 = 0))]
    show Nat.Prime 4210253
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 15991
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 15973
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 15991
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16001
    norm_num

theorem chunk31 (j : ℕ) (h1 : 992 ≤ j) (h2 : j < 1024) :
    ∃ k : ℕ, 1 ≤ k ∧
      (if k % 2 = 0 then ((4104 + 12 * j) + 2 ^ k + 1).Prime else ((4104 + 12 * j) + 2 ^ k - 1).Prime) := by
  interval_cases j
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 16073
    norm_num
  · refine ⟨12, by omega, ?_⟩
    rw [if_pos (by decide : ((12 : ℕ) % 2 = 0))]
    show Nat.Prime 20117
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16033
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 16061
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16057
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16069
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 16087
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16097
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 16111
    norm_num
  · refine ⟨15, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((15 : ℕ) % 2 = 0))]
    show Nat.Prime 48883
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 16193
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16141
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 16183
    norm_num
  · refine ⟨6, by omega, ?_⟩
    rw [if_pos (by decide : ((6 : ℕ) % 2 = 0))]
    show Nat.Prime 16229
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 16183
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16189
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 16217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16217
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16229
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 16253
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16249
    norm_num
  · refine ⟨3, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((3 : ℕ) % 2 = 0))]
    show Nat.Prime 16267
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16273
    norm_num
  · refine ⟨4, by omega, ?_⟩
    rw [if_pos (by decide : ((4 : ℕ) % 2 = 0))]
    show Nat.Prime 16301
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16301
    norm_num
  · refine ⟨5, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((5 : ℕ) % 2 = 0))]
    show Nat.Prime 16339
    norm_num
  · refine ⟨7, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((7 : ℕ) % 2 = 0))]
    show Nat.Prime 16447
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16333
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16349
    norm_num
  · refine ⟨2, by omega, ?_⟩
    rw [if_pos (by decide : ((2 : ℕ) % 2 = 0))]
    show Nat.Prime 16361
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16369
    norm_num
  · refine ⟨1, by omega, ?_⟩
    rw [if_neg (by decide : ¬ ((1 : ℕ) % 2 = 0))]
    show Nat.Prime 16381
    norm_num

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1.H1 := by
  intro m hm1 hm2 hm4 hm3
  obtain ⟨j, rfl, hj⟩ : ∃ j : ℕ, m = 4104 + 12 * j ∧ j < 1024 :=
    ⟨(m - 4104) / 12, by omega, by omega⟩
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c : ℕ, 32 * c ≤ j ∧ j < 32 * c + 32 ∧ c < 32 :=
    ⟨j / 32, by omega, by omega, by omega⟩
  interval_cases c
  · exact chunk0 j hc1 hc2
  · exact chunk1 j hc1 hc2
  · exact chunk2 j hc1 hc2
  · exact chunk3 j hc1 hc2
  · exact chunk4 j hc1 hc2
  · exact chunk5 j hc1 hc2
  · exact chunk6 j hc1 hc2
  · exact chunk7 j hc1 hc2
  · exact chunk8 j hc1 hc2
  · exact chunk9 j hc1 hc2
  · exact chunk10 j hc1 hc2
  · exact chunk11 j hc1 hc2
  · exact chunk12 j hc1 hc2
  · exact chunk13 j hc1 hc2
  · exact chunk14 j hc1 hc2
  · exact chunk15 j hc1 hc2
  · exact chunk16 j hc1 hc2
  · exact chunk17 j hc1 hc2
  · exact chunk18 j hc1 hc2
  · exact chunk19 j hc1 hc2
  · exact chunk20 j hc1 hc2
  · exact chunk21 j hc1 hc2
  · exact chunk22 j hc1 hc2
  · exact chunk23 j hc1 hc2
  · exact chunk24 j hc1 hc2
  · exact chunk25 j hc1 hc2
  · exact chunk26 j hc1 hc2
  · exact chunk27 j hc1 hc2
  · exact chunk28 j hc1 hc2
  · exact chunk29 j hc1 hc2
  · exact chunk30 j hc1 hc2
  · exact chunk31 j hc1 hc2
