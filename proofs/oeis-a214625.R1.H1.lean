import OMAReductions.R_oeis_a214625_R1

namespace OMA.Sol_oeis_a214625_R1_H1

open OMA.S_oeis_a214625

theorem fd_eq (n : ℕ) : fdCount n =
    ∑ p ∈ n.primeFactorsList.toFinset, (Nat.digits 2 (n.primeFactorsList.count p)).sum := by
  unfold fdCount Nat.primeFactors
  simp_rw [Nat.primeFactorsList_count_eq]

theorem base {x : ℕ} (h : fdCount x = 1) : ∃ i : ℕ, fdCount (g^[i] x) = 1 := ⟨0, h⟩

theorem step {x y : ℕ} (h : g x = y) (hy : ∃ i : ℕ, fdCount (g^[i] y) = 1) :
    ∃ i : ℕ, fdCount (g^[i] x) = 1 := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, h]; exact hi⟩

theorem F2 : fdCount 2 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E2 : ∃ i : ℕ, fdCount (g^[i] 2) = 1 := base F2
theorem F3 : fdCount 3 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E3 : ∃ i : ℕ, fdCount (g^[i] 3) = 1 := base F3
theorem F4 : fdCount 4 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E4 : ∃ i : ℕ, fdCount (g^[i] 4) = 1 := base F4
theorem F5 : fdCount 5 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E5 : ∃ i : ℕ, fdCount (g^[i] 5) = 1 := base F5
theorem F7 : fdCount 7 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E7 : ∃ i : ℕ, fdCount (g^[i] 7) = 1 := base F7
theorem F6 : fdCount 6 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E6 : ∃ i : ℕ, fdCount (g^[i] 6) = 1 :=
  step (y := 7) (by rw [g, F6]) E7
theorem F9 : fdCount 9 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E9 : ∃ i : ℕ, fdCount (g^[i] 9) = 1 := base F9
theorem F8 : fdCount 8 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E8 : ∃ i : ℕ, fdCount (g^[i] 8) = 1 :=
  step (y := 9) (by rw [g, F8]) E9
theorem F11 : fdCount 11 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E11 : ∃ i : ℕ, fdCount (g^[i] 11) = 1 := base F11
theorem F10 : fdCount 10 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E10 : ∃ i : ℕ, fdCount (g^[i] 10) = 1 :=
  step (y := 11) (by rw [g, F10]) E11
theorem F13 : fdCount 13 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E13 : ∃ i : ℕ, fdCount (g^[i] 13) = 1 := base F13
theorem F12 : fdCount 12 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E12 : ∃ i : ℕ, fdCount (g^[i] 12) = 1 :=
  step (y := 13) (by rw [g, F12]) E13
theorem F16 : fdCount 16 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E16 : ∃ i : ℕ, fdCount (g^[i] 16) = 1 := base F16
theorem F15 : fdCount 15 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E15 : ∃ i : ℕ, fdCount (g^[i] 15) = 1 :=
  step (y := 16) (by rw [g, F15]) E16
theorem F14 : fdCount 14 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E14 : ∃ i : ℕ, fdCount (g^[i] 14) = 1 :=
  step (y := 15) (by rw [g, F14]) E15
theorem F17 : fdCount 17 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E17 : ∃ i : ℕ, fdCount (g^[i] 17) = 1 := base F17
theorem F19 : fdCount 19 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E19 : ∃ i : ℕ, fdCount (g^[i] 19) = 1 := base F19
theorem F18 : fdCount 18 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E18 : ∃ i : ℕ, fdCount (g^[i] 18) = 1 :=
  step (y := 19) (by rw [g, F18]) E19
theorem F23 : fdCount 23 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E23 : ∃ i : ℕ, fdCount (g^[i] 23) = 1 := base F23
theorem F22 : fdCount 22 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E22 : ∃ i : ℕ, fdCount (g^[i] 22) = 1 :=
  step (y := 23) (by rw [g, F22]) E23
theorem F21 : fdCount 21 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E21 : ∃ i : ℕ, fdCount (g^[i] 21) = 1 :=
  step (y := 22) (by rw [g, F21]) E22
theorem F20 : fdCount 20 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E20 : ∃ i : ℕ, fdCount (g^[i] 20) = 1 :=
  step (y := 21) (by rw [g, F20]) E21
theorem F29 : fdCount 29 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E29 : ∃ i : ℕ, fdCount (g^[i] 29) = 1 := base F29
theorem F28 : fdCount 28 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E28 : ∃ i : ℕ, fdCount (g^[i] 28) = 1 :=
  step (y := 29) (by rw [g, F28]) E29
theorem F27 : fdCount 27 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E27 : ∃ i : ℕ, fdCount (g^[i] 27) = 1 :=
  step (y := 28) (by rw [g, F27]) E28
theorem F26 : fdCount 26 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E26 : ∃ i : ℕ, fdCount (g^[i] 26) = 1 :=
  step (y := 27) (by rw [g, F26]) E27
theorem F24 : fdCount 24 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E24 : ∃ i : ℕ, fdCount (g^[i] 24) = 1 :=
  step (y := 26) (by rw [g, F24]) E26
theorem F25 : fdCount 25 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E25 : ∃ i : ℕ, fdCount (g^[i] 25) = 1 := base F25
theorem F37 : fdCount 37 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E37 : ∃ i : ℕ, fdCount (g^[i] 37) = 1 := base F37
theorem F36 : fdCount 36 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E36 : ∃ i : ℕ, fdCount (g^[i] 36) = 1 :=
  step (y := 37) (by rw [g, F36]) E37
theorem F35 : fdCount 35 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E35 : ∃ i : ℕ, fdCount (g^[i] 35) = 1 :=
  step (y := 36) (by rw [g, F35]) E36
theorem F34 : fdCount 34 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E34 : ∃ i : ℕ, fdCount (g^[i] 34) = 1 :=
  step (y := 35) (by rw [g, F34]) E35
theorem F33 : fdCount 33 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E33 : ∃ i : ℕ, fdCount (g^[i] 33) = 1 :=
  step (y := 34) (by rw [g, F33]) E34
theorem F32 : fdCount 32 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E32 : ∃ i : ℕ, fdCount (g^[i] 32) = 1 :=
  step (y := 33) (by rw [g, F32]) E33
theorem F30 : fdCount 30 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E30 : ∃ i : ℕ, fdCount (g^[i] 30) = 1 :=
  step (y := 32) (by rw [g, F30]) E32
theorem F31 : fdCount 31 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E31 : ∃ i : ℕ, fdCount (g^[i] 31) = 1 := base F31
theorem F47 : fdCount 47 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E47 : ∃ i : ℕ, fdCount (g^[i] 47) = 1 := base F47
theorem F46 : fdCount 46 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E46 : ∃ i : ℕ, fdCount (g^[i] 46) = 1 :=
  step (y := 47) (by rw [g, F46]) E47
theorem F45 : fdCount 45 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E45 : ∃ i : ℕ, fdCount (g^[i] 45) = 1 :=
  step (y := 46) (by rw [g, F45]) E46
theorem F44 : fdCount 44 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E44 : ∃ i : ℕ, fdCount (g^[i] 44) = 1 :=
  step (y := 45) (by rw [g, F44]) E45
theorem F42 : fdCount 42 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E42 : ∃ i : ℕ, fdCount (g^[i] 42) = 1 :=
  step (y := 44) (by rw [g, F42]) E44
theorem F40 : fdCount 40 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E40 : ∃ i : ℕ, fdCount (g^[i] 40) = 1 :=
  step (y := 42) (by rw [g, F40]) E42
theorem F39 : fdCount 39 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E39 : ∃ i : ℕ, fdCount (g^[i] 39) = 1 :=
  step (y := 40) (by rw [g, F39]) E40
theorem F38 : fdCount 38 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E38 : ∃ i : ℕ, fdCount (g^[i] 38) = 1 :=
  step (y := 39) (by rw [g, F38]) E39
theorem F41 : fdCount 41 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E41 : ∃ i : ℕ, fdCount (g^[i] 41) = 1 := base F41
theorem F43 : fdCount 43 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E43 : ∃ i : ℕ, fdCount (g^[i] 43) = 1 := base F43
theorem F49 : fdCount 49 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E49 : ∃ i : ℕ, fdCount (g^[i] 49) = 1 := base F49
theorem F48 : fdCount 48 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E48 : ∃ i : ℕ, fdCount (g^[i] 48) = 1 :=
  step (y := 49) (by rw [g, F48]) E49
theorem F53 : fdCount 53 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E53 : ∃ i : ℕ, fdCount (g^[i] 53) = 1 := base F53
theorem F52 : fdCount 52 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E52 : ∃ i : ℕ, fdCount (g^[i] 52) = 1 :=
  step (y := 53) (by rw [g, F52]) E53
theorem F51 : fdCount 51 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E51 : ∃ i : ℕ, fdCount (g^[i] 51) = 1 :=
  step (y := 52) (by rw [g, F51]) E52
theorem F50 : fdCount 50 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E50 : ∃ i : ℕ, fdCount (g^[i] 50) = 1 :=
  step (y := 51) (by rw [g, F50]) E51
theorem F59 : fdCount 59 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E59 : ∃ i : ℕ, fdCount (g^[i] 59) = 1 := base F59
theorem F58 : fdCount 58 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E58 : ∃ i : ℕ, fdCount (g^[i] 58) = 1 :=
  step (y := 59) (by rw [g, F58]) E59
theorem F56 : fdCount 56 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E56 : ∃ i : ℕ, fdCount (g^[i] 56) = 1 :=
  step (y := 58) (by rw [g, F56]) E58
theorem F54 : fdCount 54 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E54 : ∃ i : ℕ, fdCount (g^[i] 54) = 1 :=
  step (y := 56) (by rw [g, F54]) E56
theorem F55 : fdCount 55 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E55 : ∃ i : ℕ, fdCount (g^[i] 55) = 1 :=
  step (y := 56) (by rw [g, F55]) E56
theorem F57 : fdCount 57 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E57 : ∃ i : ℕ, fdCount (g^[i] 57) = 1 :=
  step (y := 58) (by rw [g, F57]) E58
theorem F81 : fdCount 81 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E81 : ∃ i : ℕ, fdCount (g^[i] 81) = 1 := base F81
theorem F80 : fdCount 80 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E80 : ∃ i : ℕ, fdCount (g^[i] 80) = 1 :=
  step (y := 81) (by rw [g, F80]) E81
theorem F78 : fdCount 78 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E78 : ∃ i : ℕ, fdCount (g^[i] 78) = 1 :=
  step (y := 80) (by rw [g, F78]) E80
theorem F77 : fdCount 77 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E77 : ∃ i : ℕ, fdCount (g^[i] 77) = 1 :=
  step (y := 78) (by rw [g, F77]) E78
theorem F76 : fdCount 76 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E76 : ∃ i : ℕ, fdCount (g^[i] 76) = 1 :=
  step (y := 77) (by rw [g, F76]) E77
theorem F75 : fdCount 75 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E75 : ∃ i : ℕ, fdCount (g^[i] 75) = 1 :=
  step (y := 76) (by rw [g, F75]) E76
theorem F74 : fdCount 74 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E74 : ∃ i : ℕ, fdCount (g^[i] 74) = 1 :=
  step (y := 75) (by rw [g, F74]) E75
theorem F72 : fdCount 72 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E72 : ∃ i : ℕ, fdCount (g^[i] 72) = 1 :=
  step (y := 74) (by rw [g, F72]) E74
theorem F70 : fdCount 70 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E70 : ∃ i : ℕ, fdCount (g^[i] 70) = 1 :=
  step (y := 72) (by rw [g, F70]) E72
theorem F69 : fdCount 69 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E69 : ∃ i : ℕ, fdCount (g^[i] 69) = 1 :=
  step (y := 70) (by rw [g, F69]) E70
theorem F68 : fdCount 68 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E68 : ∃ i : ℕ, fdCount (g^[i] 68) = 1 :=
  step (y := 69) (by rw [g, F68]) E69
theorem F66 : fdCount 66 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E66 : ∃ i : ℕ, fdCount (g^[i] 66) = 1 :=
  step (y := 68) (by rw [g, F66]) E68
theorem F65 : fdCount 65 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E65 : ∃ i : ℕ, fdCount (g^[i] 65) = 1 :=
  step (y := 66) (by rw [g, F65]) E66
theorem F64 : fdCount 64 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E64 : ∃ i : ℕ, fdCount (g^[i] 64) = 1 :=
  step (y := 65) (by rw [g, F64]) E65
theorem F63 : fdCount 63 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E63 : ∃ i : ℕ, fdCount (g^[i] 63) = 1 :=
  step (y := 64) (by rw [g, F63]) E64
theorem F62 : fdCount 62 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E62 : ∃ i : ℕ, fdCount (g^[i] 62) = 1 :=
  step (y := 63) (by rw [g, F62]) E63
theorem F60 : fdCount 60 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E60 : ∃ i : ℕ, fdCount (g^[i] 60) = 1 :=
  step (y := 62) (by rw [g, F60]) E62
theorem F61 : fdCount 61 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E61 : ∃ i : ℕ, fdCount (g^[i] 61) = 1 := base F61
theorem F67 : fdCount 67 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E67 : ∃ i : ℕ, fdCount (g^[i] 67) = 1 := base F67
theorem F71 : fdCount 71 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E71 : ∃ i : ℕ, fdCount (g^[i] 71) = 1 := base F71
theorem F73 : fdCount 73 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E73 : ∃ i : ℕ, fdCount (g^[i] 73) = 1 := base F73
theorem F79 : fdCount 79 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E79 : ∃ i : ℕ, fdCount (g^[i] 79) = 1 := base F79
theorem F83 : fdCount 83 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E83 : ∃ i : ℕ, fdCount (g^[i] 83) = 1 := base F83
theorem F82 : fdCount 82 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E82 : ∃ i : ℕ, fdCount (g^[i] 82) = 1 :=
  step (y := 83) (by rw [g, F82]) E83
theorem F101 : fdCount 101 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E101 : ∃ i : ℕ, fdCount (g^[i] 101) = 1 := base F101
theorem F100 : fdCount 100 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E100 : ∃ i : ℕ, fdCount (g^[i] 100) = 1 :=
  step (y := 101) (by rw [g, F100]) E101
theorem F99 : fdCount 99 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E99 : ∃ i : ℕ, fdCount (g^[i] 99) = 1 :=
  step (y := 100) (by rw [g, F99]) E100
theorem F98 : fdCount 98 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E98 : ∃ i : ℕ, fdCount (g^[i] 98) = 1 :=
  step (y := 99) (by rw [g, F98]) E99
theorem F96 : fdCount 96 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E96 : ∃ i : ℕ, fdCount (g^[i] 96) = 1 :=
  step (y := 98) (by rw [g, F96]) E98
theorem F95 : fdCount 95 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E95 : ∃ i : ℕ, fdCount (g^[i] 95) = 1 :=
  step (y := 96) (by rw [g, F95]) E96
theorem F94 : fdCount 94 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E94 : ∃ i : ℕ, fdCount (g^[i] 94) = 1 :=
  step (y := 95) (by rw [g, F94]) E95
theorem F93 : fdCount 93 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E93 : ∃ i : ℕ, fdCount (g^[i] 93) = 1 :=
  step (y := 94) (by rw [g, F93]) E94
theorem F92 : fdCount 92 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E92 : ∃ i : ℕ, fdCount (g^[i] 92) = 1 :=
  step (y := 93) (by rw [g, F92]) E93
theorem F90 : fdCount 90 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E90 : ∃ i : ℕ, fdCount (g^[i] 90) = 1 :=
  step (y := 92) (by rw [g, F90]) E92
theorem F88 : fdCount 88 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E88 : ∃ i : ℕ, fdCount (g^[i] 88) = 1 :=
  step (y := 90) (by rw [g, F88]) E90
theorem F87 : fdCount 87 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E87 : ∃ i : ℕ, fdCount (g^[i] 87) = 1 :=
  step (y := 88) (by rw [g, F87]) E88
theorem F86 : fdCount 86 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E86 : ∃ i : ℕ, fdCount (g^[i] 86) = 1 :=
  step (y := 87) (by rw [g, F86]) E87
theorem F84 : fdCount 84 = 3 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E84 : ∃ i : ℕ, fdCount (g^[i] 84) = 1 :=
  step (y := 86) (by rw [g, F84]) E86
theorem F85 : fdCount 85 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E85 : ∃ i : ℕ, fdCount (g^[i] 85) = 1 :=
  step (y := 86) (by rw [g, F85]) E86
theorem F89 : fdCount 89 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E89 : ∃ i : ℕ, fdCount (g^[i] 89) = 1 := base F89
theorem F91 : fdCount 91 = 2 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E91 : ∃ i : ℕ, fdCount (g^[i] 91) = 1 :=
  step (y := 92) (by rw [g, F91]) E92
theorem F97 : fdCount 97 = 1 := by
  simp only [fd_eq, Nat.primeFactorsList_ofNat]
  decide
theorem E97 : ∃ i : ℕ, fdCount (g^[i] 97) = 1 := base F97

end OMA.Sol_oeis_a214625_R1_H1

open OMA.Sol_oeis_a214625_R1_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact E2
  · exact E3
  · exact E4
  · exact E5
  · exact E6
  · exact E7
  · exact E8
  · exact E9
  · exact E10
  · exact E11
  · exact E12
  · exact E13
  · exact E14
  · exact E15
  · exact E16
  · exact E17
  · exact E18
  · exact E19
  · exact E20
  · exact E21
  · exact E22
  · exact E23
  · exact E24
  · exact E25
  · exact E26
  · exact E27
  · exact E28
  · exact E29
  · exact E30
  · exact E31
  · exact E32
  · exact E33
  · exact E34
  · exact E35
  · exact E36
  · exact E37
  · exact E38
  · exact E39
  · exact E40
  · exact E41
  · exact E42
  · exact E43
  · exact E44
  · exact E45
  · exact E46
  · exact E47
  · exact E48
  · exact E49
  · exact E50
  · exact E51
  · exact E52
  · exact E53
  · exact E54
  · exact E55
  · exact E56
  · exact E57
  · exact E58
  · exact E59
  · exact E60
  · exact E61
  · exact E62
  · exact E63
  · exact E64
  · exact E65
  · exact E66
  · exact E67
  · exact E68
  · exact E69
  · exact E70
  · exact E71
  · exact E72
  · exact E73
  · exact E74
  · exact E75
  · exact E76
  · exact E77
  · exact E78
  · exact E79
  · exact E80
  · exact E81
  · exact E82
  · exact E83
  · exact E84
  · exact E85
  · exact E86
  · exact E87
  · exact E88
  · exact E89
  · exact E90
  · exact E91
  · exact E92
  · exact E93
  · exact E94
  · exact E95
  · exact E96
  · exact E97
  · exact E98
  · exact E99
  · exact E100
