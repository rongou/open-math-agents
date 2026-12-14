import OMAReductions.R_mo_269814_R1
import Mathlib

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_269814_R1.H1 := by
  intro n hpos hev hhi
  obtain ⟨k, hk⟩ := hev
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 100 := by omega
  by_cases h_1_100 : k ≤ 50
  ·
    by_cases h_1_50 : k ≤ 25
    ·
      by_cases h_1_25 : k ≤ 13
      ·
        by_cases h_1_13 : k ≤ 7
        ·
          by_cases h_1_7 : k ≤ 4
          ·
            by_cases h_1_4 : k ≤ 2
            ·
              by_cases h_1_2 : k ≤ 1
              ·
                have h_eq : k = 1 := by omega
                subst h_eq
                refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 1 = 1 := Nat.totient_one
                have hy : Nat.totient 1 = 1 := Nat.totient_one
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 2 := by omega
                subst h_eq
                refine ⟨3, 3, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              by_cases h_3_4 : k ≤ 3
              ·
                have h_eq : k = 3 := by omega
                subst h_eq
                refine ⟨3, 5, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 4 := by omega
                subst h_eq
                refine ⟨3, 7, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 7 = 6 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num)
                simp only [hx, hy]
                omega
          ·
            by_cases h_5_7 : k ≤ 6
            ·
              by_cases h_5_6 : k ≤ 5
              ·
                have h_eq : k = 5 := by omega
                subst h_eq
                refine ⟨3, 15, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 15 = 8 := (by rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 5), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 6 := by omega
                subst h_eq
                refine ⟨3, 11, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 11 = 10 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 7 := by omega
              subst h_eq
              refine ⟨3, 13, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 13 = 12 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_8_13 : k ≤ 10
          ·
            by_cases h_8_10 : k ≤ 9
            ·
              by_cases h_8_9 : k ≤ 8
              ·
                have h_eq : k = 8 := by omega
                subst h_eq
                refine ⟨5, 13, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 13 = 12 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 9 := by omega
                subst h_eq
                refine ⟨3, 17, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 17 = 16 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 10 := by omega
              subst h_eq
              refine ⟨3, 19, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 19 = 18 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_11_13 : k ≤ 12
            ·
              by_cases h_11_12 : k ≤ 11
              ·
                have h_eq : k = 11 := by omega
                subst h_eq
                refine ⟨3, 25, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 25 = 20 := (by rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 12 := by omega
                subst h_eq
                refine ⟨3, 23, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 23 = 22 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 13 := by omega
              subst h_eq
              refine ⟨3, 35, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 35 = 24 := (by rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 7), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6)]; try norm_num)
              simp only [hx, hy]
              omega
      ·
        by_cases h_14_25 : k ≤ 19
        ·
          by_cases h_14_19 : k ≤ 16
          ·
            by_cases h_14_16 : k ≤ 15
            ·
              by_cases h_14_15 : k ≤ 14
              ·
                have h_eq : k = 14 := by omega
                subst h_eq
                refine ⟨5, 35, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 35 = 24 := (by rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 7), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 15 := by omega
                subst h_eq
                refine ⟨3, 29, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 29 = 28 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 16 := by omega
              subst h_eq
              refine ⟨3, 31, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 31 = 30 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_17_19 : k ≤ 18
            ·
              by_cases h_17_18 : k ≤ 17
              ·
                have h_eq : k = 17 := by omega
                subst h_eq
                refine ⟨3, 51, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 51 = 32 := (by rw [show (51 : ℕ) = 3 * 17 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 17), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num) : Nat.totient 17 = 16)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 18 := by omega
                subst h_eq
                refine ⟨5, 51, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 51 = 32 := (by rw [show (51 : ℕ) = 3 * 17 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 17), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num) : Nat.totient 17 = 16)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 19 := by omega
              subst h_eq
              refine ⟨3, 37, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 37 = 36 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_20_25 : k ≤ 22
          ·
            by_cases h_20_22 : k ≤ 21
            ·
              by_cases h_20_21 : k ≤ 20
              ·
                have h_eq : k = 20 := by omega
                subst h_eq
                refine ⟨5, 37, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 37 = 36 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 21 := by omega
                subst h_eq
                refine ⟨3, 41, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 41 = 40 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 41)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 22 := by omega
              subst h_eq
              refine ⟨3, 43, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 43 = 42 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_23_25 : k ≤ 24
            ·
              by_cases h_23_24 : k ≤ 23
              ·
                have h_eq : k = 23 := by omega
                subst h_eq
                refine ⟨3, 69, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 69 = 44 := (by rw [show (69 : ℕ) = 3 * 23 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 23), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]; try norm_num) : Nat.totient 23 = 22)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 24 := by omega
                subst h_eq
                refine ⟨3, 47, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 47 = 46 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 25 := by omega
              subst h_eq
              refine ⟨3, 65, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 65 = 48 := (by rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 13), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num) : Nat.totient 13 = 12)]; try norm_num)
              simp only [hx, hy]
              omega
    ·
      by_cases h_26_50 : k ≤ 38
      ·
        by_cases h_26_38 : k ≤ 32
        ·
          by_cases h_26_32 : k ≤ 29
          ·
            by_cases h_26_29 : k ≤ 27
            ·
              by_cases h_26_27 : k ≤ 26
              ·
                have h_eq : k = 26 := by omega
                subst h_eq
                refine ⟨5, 65, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 65 = 48 := (by rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 13), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num) : Nat.totient 13 = 12)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 27 := by omega
                subst h_eq
                refine ⟨3, 53, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 53 = 52 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 53)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              by_cases h_28_29 : k ≤ 28
              ·
                have h_eq : k = 28 := by omega
                subst h_eq
                refine ⟨3, 81, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 81 = 54 := (by rw [show (81 : ℕ) = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 4)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 29 := by omega
                subst h_eq
                refine ⟨3, 87, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 87 = 56 := (by rw [show (87 : ℕ) = 3 * 29 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 29), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]; try norm_num) : Nat.totient 29 = 28)]; try norm_num)
                simp only [hx, hy]
                omega
          ·
            by_cases h_30_32 : k ≤ 31
            ·
              by_cases h_30_31 : k ≤ 30
              ·
                have h_eq : k = 30 := by omega
                subst h_eq
                refine ⟨3, 59, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 59 = 58 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 31 := by omega
                subst h_eq
                refine ⟨3, 61, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 61 = 60 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 61)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 32 := by omega
              subst h_eq
              refine ⟨5, 61, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 61 = 60 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 61)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_33_38 : k ≤ 35
          ·
            by_cases h_33_35 : k ≤ 34
            ·
              by_cases h_33_34 : k ≤ 33
              ·
                have h_eq : k = 33 := by omega
                subst h_eq
                refine ⟨3, 85, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 85 = 64 := (by rw [show (85 : ℕ) = 5 * 17 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 17), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num) : Nat.totient 17 = 16)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 34 := by omega
                subst h_eq
                refine ⟨3, 67, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 67 = 66 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 67)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 35 := by omega
              subst h_eq
              refine ⟨5, 67, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 67 = 66 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 67)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_36_38 : k ≤ 37
            ·
              by_cases h_36_37 : k ≤ 36
              ·
                have h_eq : k = 36 := by omega
                subst h_eq
                refine ⟨3, 71, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 71 = 70 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 37 := by omega
                subst h_eq
                refine ⟨3, 73, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 73 = 72 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 38 := by omega
              subst h_eq
              refine ⟨5, 73, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 73 = 72 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]; try norm_num)
              simp only [hx, hy]
              omega
      ·
        by_cases h_39_50 : k ≤ 44
        ·
          by_cases h_39_44 : k ≤ 41
          ·
            by_cases h_39_41 : k ≤ 40
            ·
              by_cases h_39_40 : k ≤ 39
              ·
                have h_eq : k = 39 := by omega
                subst h_eq
                refine ⟨7, 73, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 7 = 6 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num)
                have hy : Nat.totient 73 = 72 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 40 := by omega
                subst h_eq
                refine ⟨3, 79, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 79 = 78 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 79)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 41 := by omega
              subst h_eq
              refine ⟨3, 123, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 123 = 80 := (by rw [show (123 : ℕ) = 3 * 41 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 41), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 41)]; try norm_num) : Nat.totient 41 = 40)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_42_44 : k ≤ 43
            ·
              by_cases h_42_43 : k ≤ 42
              ·
                have h_eq : k = 42 := by omega
                subst h_eq
                refine ⟨3, 83, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 83 = 82 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 83)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 43 := by omega
                subst h_eq
                refine ⟨3, 129, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 129 = 84 := (by rw [show (129 : ℕ) = 3 * 43 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 43), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]; try norm_num) : Nat.totient 43 = 42)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 44 := by omega
              subst h_eq
              refine ⟨5, 129, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 129 = 84 := (by rw [show (129 : ℕ) = 3 * 43 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 43), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]; try norm_num) : Nat.totient 43 = 42)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_45_50 : k ≤ 47
          ·
            by_cases h_45_47 : k ≤ 46
            ·
              by_cases h_45_46 : k ≤ 45
              ·
                have h_eq : k = 45 := by omega
                subst h_eq
                refine ⟨3, 89, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 89 = 88 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 46 := by omega
                subst h_eq
                refine ⟨5, 89, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 89 = 88 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 47 := by omega
              subst h_eq
              refine ⟨3, 141, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 141 = 92 := (by rw [show (141 : ℕ) = 3 * 47 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 47), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num) : Nat.totient 47 = 46)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_48_50 : k ≤ 49
            ·
              by_cases h_48_49 : k ≤ 48
              ·
                have h_eq : k = 48 := by omega
                subst h_eq
                refine ⟨5, 141, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 141 = 92 := (by rw [show (141 : ℕ) = 3 * 47 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 47), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num) : Nat.totient 47 = 46)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 49 := by omega
                subst h_eq
                refine ⟨3, 97, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 97 = 96 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 97)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 50 := by omega
              subst h_eq
              refine ⟨5, 97, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 97 = 96 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 97)]; try norm_num)
              simp only [hx, hy]
              omega
  ·
    by_cases h_51_100 : k ≤ 75
    ·
      by_cases h_51_75 : k ≤ 63
      ·
        by_cases h_51_63 : k ≤ 57
        ·
          by_cases h_51_57 : k ≤ 54
          ·
            by_cases h_51_54 : k ≤ 52
            ·
              by_cases h_51_52 : k ≤ 51
              ·
                have h_eq : k = 51 := by omega
                subst h_eq
                refine ⟨3, 101, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 101 = 100 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 101)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 52 := by omega
                subst h_eq
                refine ⟨3, 103, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 103 = 102 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 103)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              by_cases h_53_54 : k ≤ 53
              ·
                have h_eq : k = 53 := by omega
                subst h_eq
                refine ⟨3, 159, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 159 = 104 := (by rw [show (159 : ℕ) = 3 * 53 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 53), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 53)]; try norm_num) : Nat.totient 53 = 52)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 54 := by omega
                subst h_eq
                refine ⟨3, 107, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 107 = 106 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 107)]; try norm_num)
                simp only [hx, hy]
                omega
          ·
            by_cases h_55_57 : k ≤ 56
            ·
              by_cases h_55_56 : k ≤ 55
              ·
                have h_eq : k = 55 := by omega
                subst h_eq
                refine ⟨3, 109, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 109 = 108 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 109)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 56 := by omega
                subst h_eq
                refine ⟨3, 121, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 121 = 110 := (by rw [show (121 : ℕ) = 11 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by norm_num : 0 < 2)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 57 := by omega
              subst h_eq
              refine ⟨3, 113, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 113 = 112 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 113)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_58_63 : k ≤ 60
          ·
            by_cases h_58_60 : k ≤ 59
            ·
              by_cases h_58_59 : k ≤ 58
              ·
                have h_eq : k = 58 := by omega
                subst h_eq
                refine ⟨5, 113, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 113 = 112 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 113)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 59 := by omega
                subst h_eq
                refine ⟨3, 177, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 177 = 116 := (by rw [show (177 : ℕ) = 3 * 59 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 59), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]; try norm_num) : Nat.totient 59 = 58)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 60 := by omega
              subst h_eq
              refine ⟨5, 177, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 177 = 116 := (by rw [show (177 : ℕ) = 3 * 59 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 59), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]; try norm_num) : Nat.totient 59 = 58)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_61_63 : k ≤ 62
            ·
              by_cases h_61_62 : k ≤ 61
              ·
                have h_eq : k = 61 := by omega
                subst h_eq
                refine ⟨3, 143, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 143 = 120 := (by rw [show (143 : ℕ) = 11 * 13 by norm_num, Nat.totient_mul (by decide : (11 : ℕ).Coprime 13), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]; try norm_num) : Nat.totient 11 = 10), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num) : Nat.totient 13 = 12)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 62 := by omega
                subst h_eq
                refine ⟨5, 143, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 143 = 120 := (by rw [show (143 : ℕ) = 11 * 13 by norm_num, Nat.totient_mul (by decide : (11 : ℕ).Coprime 13), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]; try norm_num) : Nat.totient 11 = 10), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num) : Nat.totient 13 = 12)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 63 := by omega
              subst h_eq
              refine ⟨7, 143, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 7 = 6 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num)
              have hy : Nat.totient 143 = 120 := (by rw [show (143 : ℕ) = 11 * 13 by norm_num, Nat.totient_mul (by decide : (11 : ℕ).Coprime 13), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]; try norm_num) : Nat.totient 11 = 10), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num) : Nat.totient 13 = 12)]; try norm_num)
              simp only [hx, hy]
              omega
      ·
        by_cases h_64_75 : k ≤ 69
        ·
          by_cases h_64_69 : k ≤ 66
          ·
            by_cases h_64_66 : k ≤ 65
            ·
              by_cases h_64_65 : k ≤ 64
              ·
                have h_eq : k = 64 := by omega
                subst h_eq
                refine ⟨3, 127, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 127 = 126 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 127)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 65 := by omega
                subst h_eq
                refine ⟨3, 255, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 255 = 128 := (by rw [show (255 : ℕ) = 3 * 85 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 85), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [show (85 : ℕ) = 5 * 17 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 17), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num) : Nat.totient 17 = 16)]; try norm_num) : Nat.totient 85 = 64)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 66 := by omega
              subst h_eq
              refine ⟨3, 131, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 131 = 130 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 131)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_67_69 : k ≤ 68
            ·
              by_cases h_67_68 : k ≤ 67
              ·
                have h_eq : k = 67 := by omega
                subst h_eq
                refine ⟨3, 161, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 161 = 132 := (by rw [show (161 : ℕ) = 7 * 23 by norm_num, Nat.totient_mul (by decide : (7 : ℕ).Coprime 23), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]; try norm_num) : Nat.totient 23 = 22)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 68 := by omega
                subst h_eq
                refine ⟨5, 161, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 161 = 132 := (by rw [show (161 : ℕ) = 7 * 23 by norm_num, Nat.totient_mul (by decide : (7 : ℕ).Coprime 23), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]; try norm_num) : Nat.totient 23 = 22)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 69 := by omega
              subst h_eq
              refine ⟨3, 137, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 137 = 136 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 137)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_70_75 : k ≤ 72
          ·
            by_cases h_70_72 : k ≤ 71
            ·
              by_cases h_70_71 : k ≤ 70
              ·
                have h_eq : k = 70 := by omega
                subst h_eq
                refine ⟨3, 139, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 139 = 138 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 139)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 71 := by omega
                subst h_eq
                refine ⟨3, 213, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 213 = 140 := (by rw [show (213 : ℕ) = 3 * 71 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 71), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]; try norm_num) : Nat.totient 71 = 70)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 72 := by omega
              subst h_eq
              refine ⟨5, 213, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 213 = 140 := (by rw [show (213 : ℕ) = 3 * 71 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 71), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]; try norm_num) : Nat.totient 71 = 70)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_73_75 : k ≤ 74
            ·
              by_cases h_73_74 : k ≤ 73
              ·
                have h_eq : k = 73 := by omega
                subst h_eq
                refine ⟨3, 185, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 185 = 144 := (by rw [show (185 : ℕ) = 5 * 37 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 37), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num) : Nat.totient 37 = 36)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 74 := by omega
                subst h_eq
                refine ⟨5, 185, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 185 = 144 := (by rw [show (185 : ℕ) = 5 * 37 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 37), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num) : Nat.totient 37 = 36)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 75 := by omega
              subst h_eq
              refine ⟨3, 149, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 149 = 148 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 149)]; try norm_num)
              simp only [hx, hy]
              omega
    ·
      by_cases h_76_100 : k ≤ 88
      ·
        by_cases h_76_88 : k ≤ 82
        ·
          by_cases h_76_82 : k ≤ 79
          ·
            by_cases h_76_79 : k ≤ 77
            ·
              by_cases h_76_77 : k ≤ 76
              ·
                have h_eq : k = 76 := by omega
                subst h_eq
                refine ⟨3, 151, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 151 = 150 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 151)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 77 := by omega
                subst h_eq
                refine ⟨5, 151, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 151 = 150 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 151)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              by_cases h_78_79 : k ≤ 78
              ·
                have h_eq : k = 78 := by omega
                subst h_eq
                refine ⟨7, 151, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 7 = 6 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num)
                have hy : Nat.totient 151 = 150 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 151)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 79 := by omega
                subst h_eq
                refine ⟨3, 157, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 157 = 156 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 157)]; try norm_num)
                simp only [hx, hy]
                omega
          ·
            by_cases h_80_82 : k ≤ 81
            ·
              by_cases h_80_81 : k ≤ 80
              ·
                have h_eq : k = 80 := by omega
                subst h_eq
                refine ⟨5, 157, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 157 = 156 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 157)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 81 := by omega
                subst h_eq
                refine ⟨3, 187, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 187 = 160 := (by rw [show (187 : ℕ) = 11 * 17 by norm_num, Nat.totient_mul (by decide : (11 : ℕ).Coprime 17), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]; try norm_num) : Nat.totient 11 = 10), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num) : Nat.totient 17 = 16)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 82 := by omega
              subst h_eq
              refine ⟨3, 163, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 163 = 162 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_83_88 : k ≤ 85
          ·
            by_cases h_83_85 : k ≤ 84
            ·
              by_cases h_83_84 : k ≤ 83
              ·
                have h_eq : k = 83 := by omega
                subst h_eq
                refine ⟨3, 249, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 249 = 164 := (by rw [show (249 : ℕ) = 3 * 83 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 83), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 83)]; try norm_num) : Nat.totient 83 = 82)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 84 := by omega
                subst h_eq
                refine ⟨3, 167, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 167 = 166 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 167)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 85 := by omega
              subst h_eq
              refine ⟨3, 203, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 203 = 168 := (by rw [show (203 : ℕ) = 7 * 29 by norm_num, Nat.totient_mul (by decide : (7 : ℕ).Coprime 29), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]; try norm_num) : Nat.totient 29 = 28)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_86_88 : k ≤ 87
            ·
              by_cases h_86_87 : k ≤ 86
              ·
                have h_eq : k = 86 := by omega
                subst h_eq
                refine ⟨5, 203, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 203 = 168 := (by rw [show (203 : ℕ) = 7 * 29 by norm_num, Nat.totient_mul (by decide : (7 : ℕ).Coprime 29), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num) : Nat.totient 7 = 6), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]; try norm_num) : Nat.totient 29 = 28)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 87 := by omega
                subst h_eq
                refine ⟨3, 173, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 173 = 172 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 173)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 88 := by omega
              subst h_eq
              refine ⟨5, 173, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 173 = 172 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 173)]; try norm_num)
              simp only [hx, hy]
              omega
      ·
        by_cases h_89_100 : k ≤ 94
        ·
          by_cases h_89_94 : k ≤ 91
          ·
            by_cases h_89_91 : k ≤ 90
            ·
              by_cases h_89_90 : k ≤ 89
              ·
                have h_eq : k = 89 := by omega
                subst h_eq
                refine ⟨3, 267, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 267 = 176 := (by rw [show (267 : ℕ) = 3 * 89 by norm_num, Nat.totient_mul (by decide : (3 : ℕ).Coprime 89), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num) : Nat.totient 3 = 2), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 89)]; try norm_num) : Nat.totient 89 = 88)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 90 := by omega
                subst h_eq
                refine ⟨3, 179, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 179 = 178 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 179)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 91 := by omega
              subst h_eq
              refine ⟨3, 181, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 181 = 180 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 181)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_92_94 : k ≤ 93
            ·
              by_cases h_92_93 : k ≤ 92
              ·
                have h_eq : k = 92 := by omega
                subst h_eq
                refine ⟨5, 181, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 181 = 180 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 181)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 93 := by omega
                subst h_eq
                refine ⟨3, 235, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 235 = 184 := (by rw [show (235 : ℕ) = 5 * 47 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 47), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num) : Nat.totient 47 = 46)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 94 := by omega
              subst h_eq
              refine ⟨5, 235, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
              have hy : Nat.totient 235 = 184 := (by rw [show (235 : ℕ) = 5 * 47 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 47), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num) : Nat.totient 47 = 46)]; try norm_num)
              simp only [hx, hy]
              omega
        ·
          by_cases h_95_100 : k ≤ 97
          ·
            by_cases h_95_97 : k ≤ 96
            ·
              by_cases h_95_96 : k ≤ 95
              ·
                have h_eq : k = 95 := by omega
                subst h_eq
                refine ⟨7, 235, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 7 = 6 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; try norm_num)
                have hy : Nat.totient 235 = 184 := (by rw [show (235 : ℕ) = 5 * 47 by norm_num, Nat.totient_mul (by decide : (5 : ℕ).Coprime 47), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num) : Nat.totient 5 = 4), ((by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]; try norm_num) : Nat.totient 47 = 46)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 96 := by omega
                subst h_eq
                refine ⟨3, 191, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 191 = 190 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 191)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 97 := by omega
              subst h_eq
              refine ⟨3, 193, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 193 = 192 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 193)]; try norm_num)
              simp only [hx, hy]
              omega
          ·
            by_cases h_98_100 : k ≤ 99
            ·
              by_cases h_98_99 : k ≤ 98
              ·
                have h_eq : k = 98 := by omega
                subst h_eq
                refine ⟨5, 193, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 5 = 4 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num)
                have hy : Nat.totient 193 = 192 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 193)]; try norm_num)
                simp only [hx, hy]
                omega
              ·
                have h_eq : k = 99 := by omega
                subst h_eq
                refine ⟨3, 197, by norm_num, by norm_num, ?_⟩
                have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
                have hy : Nat.totient 197 = 196 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 197)]; try norm_num)
                simp only [hx, hy]
                omega
            ·
              have h_eq : k = 100 := by omega
              subst h_eq
              refine ⟨3, 199, by norm_num, by norm_num, ?_⟩
              have hx : Nat.totient 3 = 2 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; try norm_num)
              have hy : Nat.totient 199 = 198 := (by rw [Nat.totient_prime (by norm_num : Nat.Prime 199)]; try norm_num)
              simp only [hx, hy]
              omega
