import OMAReductions.R_oeis_a259916_R1

-- Evaluate both arithmetic functions from short lists of prime factors.
private def divisorSum (factors : List ℕ) : ℕ :=
  ∏ p ∈ factors.toFinset, ∑ j ∈ Finset.range (factors.count p + 1), p ^ j

private def phiFromFactors (m : ℕ) (factors : List ℕ) : ℕ :=
  (m / ∏ p ∈ factors.toFinset, p) * ∏ p ∈ factors.toFinset, (p - 1)

private def HasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

private theorem certificate (n k a b : ℕ) (hk : 0 < k := by decide)
    (hs : divisorSum k.primeFactorsList = a * a := by
      simp only [Nat.primeFactorsList_ofNat] <;> decide)
    (ht : phiFromFactors (k * n) (k * n).primeFactorsList = b * b := by
      simp only [Nat.reduceMul, Nat.primeFactorsList_ofNat] <;> decide) : HasWitness n := by
  refine ⟨k, hk, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · simpa only [Nat.sum_divisors (Nat.ne_of_gt hk), Nat.primeFactors,
      ← Nat.primeFactorsList_count_eq, divisorSum] using hs
  · simpa only [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors, phiFromFactors] using ht

private theorem cases1to10 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 10) : HasWitness n := by
  interval_cases n
  · exact certificate 1 1 1 1
  · exact certificate 2 1 1 1
  · exact certificate 3 210 24 12
  · exact certificate 4 3 2 2
  · exact certificate 5 1 1 2
  · exact certificate 6 170 18 16
  · exact certificate 7 81 11 18
  · exact certificate 8 1 1 2
  · exact certificate 9 70 12 12
  · exact certificate 10 1 1 2

private theorem cases11to20 (n : ℕ) (hl : 11 ≤ n) (hu : n ≤ 20) : HasWitness n := by
  interval_cases n
  · exact certificate 11 400 31 40
  · exact certificate 12 1 1 2
  · exact certificate 13 210 24 24
  · exact certificate 14 81 11 18
  · exact certificate 15 357 24 48
  · exact certificate 16 3 2 4
  · exact certificate 17 1 1 4
  · exact certificate 18 119 12 24
  · exact certificate 19 3 2 6
  · exact certificate 20 3 2 4

private theorem cases21to30 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 30) : HasWitness n := by
  interval_cases n
  · exact certificate 21 3 2 6
  · exact certificate 22 651 32 60
  · exact certificate 23 1990 60 132
  · exact certificate 24 170 18 32
  · exact certificate 25 66 12 20
  · exact certificate 26 70 12 24
  · exact certificate 27 210 24 36
  · exact certificate 28 884 42 96
  · exact certificate 29 3810 96 168
  · exact certificate 30 357 24 48

private theorem cases31to40 (n : ℕ) (hl : 31 ≤ n) (hu : n ≤ 40) : HasWitness n := by
  interval_cases n
  · exact certificate 31 1066 42 120
  · exact certificate 32 1 1 4
  · exact certificate 33 217 16 60
  · exact certificate 34 1 1 4
  · exact certificate 35 81 11 36
  · exact certificate 36 3 2 6
  · exact certificate 37 1 1 6
  · exact certificate 38 3 2 6
  · exact certificate 39 70 12 24
  · exact certificate 40 1 1 4

private theorem cases41to50 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 50) : HasWitness n := by
  interval_cases n
  · exact certificate 41 22 6 20
  · exact certificate 42 3 2 6
  · exact certificate 43 1624 60 168
  · exact certificate 44 217 16 60
  · exact certificate 45 119 12 48
  · exact certificate 46 3383 60 264
  · exact certificate 47 11510 144 460
  · exact certificate 48 1 1 4
  · exact certificate 49 364 28 84
  · exact certificate 50 22 6 20

private theorem cases51to60 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 60) : HasWitness n := by
  interval_cases n
  · exact certificate 51 210 24 48
  · exact certificate 52 81 11 36
  · exact certificate 53 8743 100 624
  · exact certificate 54 170 18 48
  · exact certificate 55 510 36 80
  · exact certificate 56 81 11 36
  · exact certificate 57 1 1 6
  · exact certificate 58 1270 48 168
  · exact certificate 59 2902 66 290
  · exact certificate 60 1 1 4

private theorem cases61to70 (n : ℕ) (hl : 61 ≤ n) (hu : n ≤ 70) : HasWitness n := by
  interval_cases n
  · exact certificate 61 385 24 120
  · exact certificate 62 1155 48 120
  · exact certificate 63 1 1 6
  · exact certificate 64 3 2 8
  · exact certificate 65 357 24 96
  · exact certificate 66 217 16 60
  · exact certificate 67 966 48 132
  · exact certificate 68 3 2 8
  · exact certificate 69 4179 80 396
  · exact certificate 70 81 11 36

private theorem cases71to80 (n : ℕ) (hl : 71 ≤ n) (hu : n ≤ 80) : HasWitness n := by
  interval_cases n
  · exact certificate 71 10447 104 840
  · exact certificate 72 119 12 48
  · exact certificate 73 3 2 12
  · exact certificate 74 1 1 6
  · exact certificate 75 22 6 20
  · exact certificate 76 1 1 6
  · exact certificate 77 930 48 120
  · exact certificate 78 119 12 48
  · exact certificate 79 742 36 156
  · exact certificate 80 3 2 8

private theorem cases81to90 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 90) : HasWitness n := by
  interval_cases n
  · exact certificate 81 70 12 36
  · exact certificate 82 66 12 40
  · exact certificate 83 721655 972 6560
  · exact certificate 84 510 36 96
  · exact certificate 85 1 1 8
  · exact certificate 86 2667 64 252
  · exact certificate 87 1270 48 168
  · exact certificate 88 651 32 120
  · exact certificate 89 115 12 88
  · exact certificate 90 119 12 48

private theorem cases91to100 (n : ℕ) (hl : 91 ≤ n) (hu : n ≤ 100) : HasWitness n := by
  interval_cases n
  · exact certificate 91 3 2 12
  · exact certificate 92 1990 60 264
  · exact certificate 93 385 24 120
  · exact certificate 94 19567 144 920
  · exact certificate 95 3 2 12
  · exact certificate 96 170 18 64
  · exact certificate 97 70 12 48
  · exact certificate 98 679 28 168
  · exact certificate 99 651 32 180
  · exact certificate 100 66 12 40

theorem OMA.solution : OMA.R_oeis_a259916_R1.H1 := by
  intro n hn hu
  by_cases h10 : n ≤ 10
  · exact cases1to10 n (by omega) h10
  by_cases h20 : n ≤ 20
  · exact cases11to20 n (by omega) h20
  by_cases h30 : n ≤ 30
  · exact cases21to30 n (by omega) h30
  by_cases h40 : n ≤ 40
  · exact cases31to40 n (by omega) h40
  by_cases h50 : n ≤ 50
  · exact cases41to50 n (by omega) h50
  by_cases h60 : n ≤ 60
  · exact cases51to60 n (by omega) h60
  by_cases h70 : n ≤ 70
  · exact cases61to70 n (by omega) h70
  by_cases h80 : n ≤ 80
  · exact cases71to80 n (by omega) h80
  by_cases h90 : n ≤ 90
  · exact cases81to90 n (by omega) h90
  exact cases91to100 n (by omega) hu
