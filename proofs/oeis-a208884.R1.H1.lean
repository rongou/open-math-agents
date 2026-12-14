import OMAReductions.R_oeis_a208884_R1

-- Step oeis-a208884.R1.H1: hypothesis H1 of reduction oeis-a208884.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot)
-- H1 := ∀ m : ℕ, m ≤ 303 → Odd m → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a208884.a n = m

namespace A208884Cert

open OMA.S_oeis_a208884

/-- Odd part by repeated halving, with fuel. -/
def oddF : ℕ → ℕ → ℕ
  | 0, x => x
  | f+1, x => if x % 2 = 0 ∧ 0 < x then oddF f (x / 2) else x

/-- `run k n v` steps the recurrence `k` times from `(n, v)`. -/
def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k+1, n, v => run k (n+1) (oddF (v + n + 1) (v + n + 1))

theorem oddF_eq : ∀ f x, x ≤ f → oddF f x = oddPart x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp [oddF, oddPart]
  | succ f ih =>
    intro x hx
    unfold oddF
    split_ifs with h
    · rw [ih (x / 2) (by omega)]
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy : y ≠ 0 := by omega
      simp only [oddPart]
      rw [Nat.mul_div_cancel_left y (by norm_num : 0 < 2),
        padicValNat.mul (by norm_num) hy, padicValNat.self (by norm_num), pow_add, pow_one,
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    · simp only [oddPart]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hodd : ¬ 2 ∣ x := by omega
        rw [padicValNat.eq_zero_of_not_dvd hodd]; simp

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = oddF (a n + n + 1) (a n + n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [oddF_eq _ _ le_rfl]
  simp only [a]
  congr 1

theorem run_spec : ∀ k n v, 1 ≤ n → a n = v → a (n + k) = run k n v := by
  intro k
  induction k with
  | zero => intro n v _ h; simpa [run] using h
  | succ k ih =>
    intro n v hn h
    rw [show n + (k + 1) = (n + 1) + k by omega]
    simp only [run]
    apply ih (n + 1) _ (by omega)
    rw [a_succ n hn, h]

theorem cp_1 : a 1 = 1 := rfl
theorem cp_301 : a 301 = 547 := (run_spec 300 1 1 (by norm_num) cp_1).trans (by decide +kernel)
theorem cp_601 : a 601 = 575 := (run_spec 300 301 547 (by norm_num) cp_301).trans (by decide +kernel)
theorem cp_901 : a 901 = 1473 := (run_spec 300 601 575 (by norm_num) cp_601).trans (by decide +kernel)
theorem cp_1201 : a 1201 = 815 := (run_spec 300 901 1473 (by norm_num) cp_901).trans (by decide +kernel)
theorem cp_1501 : a 1501 = 1167 := (run_spec 300 1201 815 (by norm_num) cp_1201).trans (by decide +kernel)
theorem cp_1801 : a 1801 = 2691 := (run_spec 300 1501 1167 (by norm_num) cp_1501).trans (by decide +kernel)
theorem cp_2101 : a 2101 = 4123 := (run_spec 300 1801 2691 (by norm_num) cp_1801).trans (by decide +kernel)
theorem cp_2401 : a 2401 = 1403 := (run_spec 300 2101 4123 (by norm_num) cp_2101).trans (by decide +kernel)
theorem cp_2701 : a 2701 = 5185 := (run_spec 300 2401 1403 (by norm_num) cp_2401).trans (by decide +kernel)
theorem cp_3001 : a 3001 = 4237 := (run_spec 300 2701 5185 (by norm_num) cp_2701).trans (by decide +kernel)
theorem cp_3301 : a 3301 = 429 := (run_spec 300 3001 4237 (by norm_num) cp_3001).trans (by decide +kernel)
theorem cp_3601 : a 3601 = 1 := (run_spec 300 3301 429 (by norm_num) cp_3301).trans (by decide +kernel)
theorem cp_3901 : a 3901 = 6829 := (run_spec 300 3601 1 (by norm_num) cp_3601).trans (by decide +kernel)
theorem cp_4201 : a 4201 = 8363 := (run_spec 300 3901 6829 (by norm_num) cp_3901).trans (by decide +kernel)
theorem cp_4501 : a 4501 = 2447 := (run_spec 300 4201 8363 (by norm_num) cp_4201).trans (by decide +kernel)
theorem cp_4801 : a 4801 = 727 := (run_spec 300 4501 2447 (by norm_num) cp_4501).trans (by decide +kernel)
theorem cp_5101 : a 5101 = 7661 := (run_spec 300 4801 727 (by norm_num) cp_4801).trans (by decide +kernel)
theorem cp_5401 : a 5401 = 4491 := (run_spec 300 5101 7661 (by norm_num) cp_5101).trans (by decide +kernel)
theorem cp_5701 : a 5701 = 10383 := (run_spec 300 5401 4491 (by norm_num) cp_5401).trans (by decide +kernel)
theorem cp_6001 : a 6001 = 6591 := (run_spec 300 5701 10383 (by norm_num) cp_5701).trans (by decide +kernel)
theorem cp_6301 : a 6301 = 3923 := (run_spec 300 6001 6591 (by norm_num) cp_6001).trans (by decide +kernel)
theorem cp_6601 : a 6601 = 2531 := (run_spec 300 6301 3923 (by norm_num) cp_6301).trans (by decide +kernel)
theorem cp_6901 : a 6901 = 8055 := (run_spec 300 6601 2531 (by norm_num) cp_6601).trans (by decide +kernel)
theorem cp_7201 : a 7201 = 7481 := (run_spec 300 6901 8055 (by norm_num) cp_6901).trans (by decide +kernel)
theorem cp_7501 : a 7501 = 13149 := (run_spec 300 7201 7481 (by norm_num) cp_7201).trans (by decide +kernel)
theorem cp_7801 : a 7801 = 4141 := (run_spec 300 7501 13149 (by norm_num) cp_7501).trans (by decide +kernel)
theorem cp_8101 : a 8101 = 12079 := (run_spec 300 7801 4141 (by norm_num) cp_7801).trans (by decide +kernel)
theorem cp_8401 : a 8401 = 7851 := (run_spec 300 8101 12079 (by norm_num) cp_8101).trans (by decide +kernel)
theorem cp_8701 : a 8701 = 14519 := (run_spec 300 8401 7851 (by norm_num) cp_8401).trans (by decide +kernel)
theorem cp_9001 : a 9001 = 5999 := (run_spec 300 8701 14519 (by norm_num) cp_8701).trans (by decide +kernel)
theorem cp_9301 : a 9301 = 5927 := (run_spec 300 9001 5999 (by norm_num) cp_9001).trans (by decide +kernel)
theorem cp_9601 : a 9601 = 5459 := (run_spec 300 9301 5927 (by norm_num) cp_9301).trans (by decide +kernel)
theorem cp_9901 : a 9901 = 12823 := (run_spec 300 9601 5459 (by norm_num) cp_9601).trans (by decide +kernel)
theorem cp_10201 : a 10201 = 7795 := (run_spec 300 9901 12823 (by norm_num) cp_9901).trans (by decide +kernel)
theorem cp_10501 : a 10501 = 20223 := (run_spec 300 10201 7795 (by norm_num) cp_10201).trans (by decide +kernel)
theorem cp_10801 : a 10801 = 4253 := (run_spec 300 10501 20223 (by norm_num) cp_10501).trans (by decide +kernel)
theorem cp_11101 : a 11101 = 4315 := (run_spec 300 10801 4253 (by norm_num) cp_10801).trans (by decide +kernel)
theorem cp_11401 : a 11401 = 15643 := (run_spec 300 11101 4315 (by norm_num) cp_11101).trans (by decide +kernel)
theorem cp_11701 : a 11701 = 6817 := (run_spec 300 11401 15643 (by norm_num) cp_11401).trans (by decide +kernel)
theorem cp_12001 : a 12001 = 18027 := (run_spec 300 11701 6817 (by norm_num) cp_11701).trans (by decide +kernel)
theorem cp_12301 : a 12301 = 13033 := (run_spec 300 12001 18027 (by norm_num) cp_12001).trans (by decide +kernel)
theorem cp_12601 : a 12601 = 17631 := (run_spec 300 12301 13033 (by norm_num) cp_12301).trans (by decide +kernel)
theorem cp_12901 : a 12901 = 5149 := (run_spec 300 12601 17631 (by norm_num) cp_12601).trans (by decide +kernel)
theorem cp_13201 : a 13201 = 6827 := (run_spec 300 12901 5149 (by norm_num) cp_12901).trans (by decide +kernel)
theorem cp_13501 : a 13501 = 5503 := (run_spec 300 13201 6827 (by norm_num) cp_13201).trans (by decide +kernel)
theorem cp_13801 : a 13801 = 4955 := (run_spec 300 13501 5503 (by norm_num) cp_13501).trans (by decide +kernel)
theorem cp_14101 : a 14101 = 7483 := (run_spec 300 13801 4955 (by norm_num) cp_13801).trans (by decide +kernel)
theorem cp_14401 : a 14401 = 25229 := (run_spec 300 14101 7483 (by norm_num) cp_14101).trans (by decide +kernel)
theorem cp_14701 : a 14701 = 13215 := (run_spec 300 14401 25229 (by norm_num) cp_14401).trans (by decide +kernel)
theorem cp_15001 : a 15001 = 19647 := (run_spec 300 14701 13215 (by norm_num) cp_14701).trans (by decide +kernel)
theorem cp_15301 : a 15301 = 27921 := (run_spec 300 15001 19647 (by norm_num) cp_15001).trans (by decide +kernel)
theorem cp_15601 : a 15601 = 25325 := (run_spec 300 15301 27921 (by norm_num) cp_15301).trans (by decide +kernel)
theorem cp_15901 : a 15901 = 21603 := (run_spec 300 15601 25325 (by norm_num) cp_15601).trans (by decide +kernel)
theorem cp_16201 : a 16201 = 13431 := (run_spec 300 15901 21603 (by norm_num) cp_15901).trans (by decide +kernel)
theorem cp_16501 : a 16501 = 4499 := (run_spec 300 16201 13431 (by norm_num) cp_16201).trans (by decide +kernel)
theorem cp_16801 : a 16801 = 31963 := (run_spec 300 16501 4499 (by norm_num) cp_16501).trans (by decide +kernel)
theorem cp_17101 : a 17101 = 5643 := (run_spec 300 16801 31963 (by norm_num) cp_16801).trans (by decide +kernel)
theorem cp_17401 : a 17401 = 28089 := (run_spec 300 17101 5643 (by norm_num) cp_17101).trans (by decide +kernel)
theorem cp_17701 : a 17701 = 13579 := (run_spec 300 17401 28089 (by norm_num) cp_17401).trans (by decide +kernel)
theorem cp_18001 : a 18001 = 11681 := (run_spec 300 17701 13579 (by norm_num) cp_17701).trans (by decide +kernel)
theorem cp_18301 : a 18301 = 4897 := (run_spec 300 18001 11681 (by norm_num) cp_18001).trans (by decide +kernel)
theorem cp_18601 : a 18601 = 11375 := (run_spec 300 18301 4897 (by norm_num) cp_18301).trans (by decide +kernel)
theorem cp_18901 : a 18901 = 35973 := (run_spec 300 18601 11375 (by norm_num) cp_18601).trans (by decide +kernel)
theorem cp_19201 : a 19201 = 1263 := (run_spec 300 18901 35973 (by norm_num) cp_18901).trans (by decide +kernel)
theorem cp_19501 : a 19501 = 4963 := (run_spec 300 19201 1263 (by norm_num) cp_19201).trans (by decide +kernel)
theorem cp_19801 : a 19801 = 29007 := (run_spec 300 19501 4963 (by norm_num) cp_19501).trans (by decide +kernel)
theorem cp_20101 : a 20101 = 37737 := (run_spec 300 19801 29007 (by norm_num) cp_19801).trans (by decide +kernel)
theorem cp_20401 : a 20401 = 16459 := (run_spec 300 20101 37737 (by norm_num) cp_20101).trans (by decide +kernel)
theorem cp_20701 : a 20701 = 1931 := (run_spec 300 20401 16459 (by norm_num) cp_20401).trans (by decide +kernel)
theorem cp_21001 : a 21001 = 40289 := (run_spec 300 20701 1931 (by norm_num) cp_20701).trans (by decide +kernel)
theorem cp_21301 : a 21301 = 36979 := (run_spec 300 21001 40289 (by norm_num) cp_21001).trans (by decide +kernel)
theorem cp_21601 : a 21601 = 28505 := (run_spec 300 21301 36979 (by norm_num) cp_21301).trans (by decide +kernel)
theorem cp_21901 : a 21901 = 23665 := (run_spec 300 21601 28505 (by norm_num) cp_21601).trans (by decide +kernel)
theorem cp_22201 : a 22201 = 3369 := (run_spec 300 21901 23665 (by norm_num) cp_21901).trans (by decide +kernel)
theorem cp_22501 : a 22501 = 1755 := (run_spec 300 22201 3369 (by norm_num) cp_22201).trans (by decide +kernel)
theorem cp_22801 : a 22801 = 7289 := (run_spec 300 22501 1755 (by norm_num) cp_22501).trans (by decide +kernel)
theorem cp_23101 : a 23101 = 731 := (run_spec 300 22801 7289 (by norm_num) cp_22801).trans (by decide +kernel)
theorem cp_23401 : a 23401 = 31909 := (run_spec 300 23101 731 (by norm_num) cp_23101).trans (by decide +kernel)
theorem cp_23701 : a 23701 = 2569 := (run_spec 300 23401 31909 (by norm_num) cp_23401).trans (by decide +kernel)
theorem cp_24001 : a 24001 = 22577 := (run_spec 300 23701 2569 (by norm_num) cp_23701).trans (by decide +kernel)
theorem cp_24301 : a 24301 = 17457 := (run_spec 300 24001 22577 (by norm_num) cp_24001).trans (by decide +kernel)
theorem cp_24601 : a 24601 = 42019 := (run_spec 300 24301 17457 (by norm_num) cp_24301).trans (by decide +kernel)
theorem cp_24901 : a 24901 = 42119 := (run_spec 300 24601 42019 (by norm_num) cp_24601).trans (by decide +kernel)
theorem cp_25201 : a 25201 = 1253 := (run_spec 300 24901 42119 (by norm_num) cp_24901).trans (by decide +kernel)
theorem cp_25501 : a 25501 = 733 := (run_spec 300 25201 1253 (by norm_num) cp_25201).trans (by decide +kernel)
theorem cp_25801 : a 25801 = 32583 := (run_spec 300 25501 733 (by norm_num) cp_25501).trans (by decide +kernel)
theorem cp_26101 : a 26101 = 31725 := (run_spec 300 25801 32583 (by norm_num) cp_25801).trans (by decide +kernel)
theorem cp_26401 : a 26401 = 47495 := (run_spec 300 26101 31725 (by norm_num) cp_26101).trans (by decide +kernel)
theorem cp_26701 : a 26701 = 45087 := (run_spec 300 26401 47495 (by norm_num) cp_26401).trans (by decide +kernel)
theorem cp_27001 : a 27001 = 50529 := (run_spec 300 26701 45087 (by norm_num) cp_26701).trans (by decide +kernel)
theorem cp_27301 : a 27301 = 4545 := (run_spec 300 27001 50529 (by norm_num) cp_27001).trans (by decide +kernel)
theorem cp_27601 : a 27601 = 21029 := (run_spec 300 27301 4545 (by norm_num) cp_27301).trans (by decide +kernel)
theorem cp_27901 : a 27901 = 14997 := (run_spec 300 27601 21029 (by norm_num) cp_27601).trans (by decide +kernel)
theorem cp_28201 : a 28201 = 34763 := (run_spec 300 27901 14997 (by norm_num) cp_27901).trans (by decide +kernel)
theorem cp_28501 : a 28501 = 7883 := (run_spec 300 28201 34763 (by norm_num) cp_28201).trans (by decide +kernel)
theorem cp_28801 : a 28801 = 27045 := (run_spec 300 28501 7883 (by norm_num) cp_28501).trans (by decide +kernel)
theorem cp_29101 : a 29101 = 6583 := (run_spec 300 28801 27045 (by norm_num) cp_28801).trans (by decide +kernel)
theorem cp_29401 : a 29401 = 52885 := (run_spec 300 29101 6583 (by norm_num) cp_29101).trans (by decide +kernel)
theorem cp_29701 : a 29701 = 7447 := (run_spec 300 29401 52885 (by norm_num) cp_29401).trans (by decide +kernel)
theorem cp_30001 : a 30001 = 22109 := (run_spec 300 29701 7447 (by norm_num) cp_29701).trans (by decide +kernel)
theorem cp_30301 : a 30301 = 1695 := (run_spec 300 30001 22109 (by norm_num) cp_30001).trans (by decide +kernel)
theorem cp_30601 : a 30601 = 49733 := (run_spec 300 30301 1695 (by norm_num) cp_30301).trans (by decide +kernel)
theorem cp_30901 : a 30901 = 54957 := (run_spec 300 30601 49733 (by norm_num) cp_30601).trans (by decide +kernel)
theorem cp_31201 : a 31201 = 15015 := (run_spec 300 30901 54957 (by norm_num) cp_30901).trans (by decide +kernel)
theorem cp_31501 : a 31501 = 16279 := (run_spec 300 31201 15015 (by norm_num) cp_31201).trans (by decide +kernel)
theorem cp_31801 : a 31801 = 23787 := (run_spec 300 31501 16279 (by norm_num) cp_31501).trans (by decide +kernel)
theorem cp_32101 : a 32101 = 25923 := (run_spec 300 31801 23787 (by norm_num) cp_31801).trans (by decide +kernel)
theorem cp_32401 : a 32401 = 22999 := (run_spec 300 32101 25923 (by norm_num) cp_32101).trans (by decide +kernel)
theorem cp_32701 : a 32701 = 35017 := (run_spec 300 32401 22999 (by norm_num) cp_32401).trans (by decide +kernel)
theorem cp_33001 : a 33001 = 62105 := (run_spec 300 32701 35017 (by norm_num) cp_32701).trans (by decide +kernel)
theorem cp_33301 : a 33301 = 62715 := (run_spec 300 33001 62105 (by norm_num) cp_33001).trans (by decide +kernel)
theorem cp_33601 : a 33601 = 20933 := (run_spec 300 33301 62715 (by norm_num) cp_33301).trans (by decide +kernel)
theorem cp_33901 : a 33901 = 21215 := (run_spec 300 33601 20933 (by norm_num) cp_33601).trans (by decide +kernel)
theorem cp_34201 : a 34201 = 21403 := (run_spec 300 33901 21215 (by norm_num) cp_33901).trans (by decide +kernel)
theorem cp_34501 : a 34501 = 32779 := (run_spec 300 34201 21403 (by norm_num) cp_34201).trans (by decide +kernel)
theorem cp_34801 : a 34801 = 32985 := (run_spec 300 34501 32779 (by norm_num) cp_34501).trans (by decide +kernel)
theorem cp_35101 : a 35101 = 20941 := (run_spec 300 34801 32985 (by norm_num) cp_34801).trans (by decide +kernel)
theorem cp_35401 : a 35401 = 48207 := (run_spec 300 35101 20941 (by norm_num) cp_35101).trans (by decide +kernel)
theorem cp_35701 : a 35701 = 6659 := (run_spec 300 35401 48207 (by norm_num) cp_35401).trans (by decide +kernel)
theorem cp_36001 : a 36001 = 62065 := (run_spec 300 35701 6659 (by norm_num) cp_35701).trans (by decide +kernel)
theorem cp_36301 : a 36301 = 44995 := (run_spec 300 36001 62065 (by norm_num) cp_36001).trans (by decide +kernel)
theorem cp_36601 : a 36601 = 51107 := (run_spec 300 36301 44995 (by norm_num) cp_36301).trans (by decide +kernel)
theorem cp_36901 : a 36901 = 38229 := (run_spec 300 36601 51107 (by norm_num) cp_36601).trans (by decide +kernel)
theorem cp_37201 : a 37201 = 51071 := (run_spec 300 36901 38229 (by norm_num) cp_36901).trans (by decide +kernel)
theorem cp_37501 : a 37501 = 18197 := (run_spec 300 37201 51071 (by norm_num) cp_37201).trans (by decide +kernel)
theorem cp_37801 : a 37801 = 58413 := (run_spec 300 37501 18197 (by norm_num) cp_37501).trans (by decide +kernel)
theorem cp_38101 : a 38101 = 53771 := (run_spec 300 37801 58413 (by norm_num) cp_37801).trans (by decide +kernel)
theorem cp_38401 : a 38401 = 36571 := (run_spec 300 38101 53771 (by norm_num) cp_38101).trans (by decide +kernel)
theorem cp_38701 : a 38701 = 68663 := (run_spec 300 38401 36571 (by norm_num) cp_38401).trans (by decide +kernel)
theorem cp_39001 : a 39001 = 27135 := (run_spec 300 38701 68663 (by norm_num) cp_38701).trans (by decide +kernel)
theorem cp_39301 : a 39301 = 44311 := (run_spec 300 39001 27135 (by norm_num) cp_39001).trans (by decide +kernel)
theorem cp_39601 : a 39601 = 64031 := (run_spec 300 39301 44311 (by norm_num) cp_39301).trans (by decide +kernel)
theorem cp_39901 : a 39901 = 57579 := (run_spec 300 39601 64031 (by norm_num) cp_39601).trans (by decide +kernel)
theorem cp_40201 : a 40201 = 22247 := (run_spec 300 39901 57579 (by norm_num) cp_39901).trans (by decide +kernel)
theorem cp_40501 : a 40501 = 20747 := (run_spec 300 40201 22247 (by norm_num) cp_40201).trans (by decide +kernel)
theorem cp_40801 : a 40801 = 35935 := (run_spec 300 40501 20747 (by norm_num) cp_40501).trans (by decide +kernel)
theorem cp_41101 : a 41101 = 82127 := (run_spec 300 40801 35935 (by norm_num) cp_40801).trans (by decide +kernel)
theorem cp_41401 : a 41401 = 18237 := (run_spec 300 41101 82127 (by norm_num) cp_41101).trans (by decide +kernel)
theorem cp_41701 : a 41701 = 34049 := (run_spec 300 41401 18237 (by norm_num) cp_41401).trans (by decide +kernel)
theorem cp_42001 : a 42001 = 71119 := (run_spec 300 41701 34049 (by norm_num) cp_41701).trans (by decide +kernel)
theorem cp_42301 : a 42301 = 45699 := (run_spec 300 42001 71119 (by norm_num) cp_42001).trans (by decide +kernel)
theorem cp_42601 : a 42601 = 5835 := (run_spec 300 42301 45699 (by norm_num) cp_42301).trans (by decide +kernel)
theorem cp_42901 : a 42901 = 10701 := (run_spec 300 42601 5835 (by norm_num) cp_42601).trans (by decide +kernel)
theorem cp_43201 : a 43201 = 2027 := (run_spec 300 42901 10701 (by norm_num) cp_42901).trans (by decide +kernel)
theorem cp_43501 : a 43501 = 75895 := (run_spec 300 43201 2027 (by norm_num) cp_43201).trans (by decide +kernel)
theorem cp_43801 : a 43801 = 46575 := (run_spec 300 43501 75895 (by norm_num) cp_43501).trans (by decide +kernel)
theorem cp_44101 : a 44101 = 10645 := (run_spec 300 43801 46575 (by norm_num) cp_43801).trans (by decide +kernel)
theorem cp_44401 : a 44401 = 36237 := (run_spec 300 44101 10645 (by norm_num) cp_44101).trans (by decide +kernel)
theorem cp_44701 : a 44701 = 7235 := (run_spec 300 44401 36237 (by norm_num) cp_44401).trans (by decide +kernel)
theorem cp_45001 : a 45001 = 45503 := (run_spec 300 44701 7235 (by norm_num) cp_44701).trans (by decide +kernel)
theorem cp_45301 : a 45301 = 89727 := (run_spec 300 45001 45503 (by norm_num) cp_45001).trans (by decide +kernel)
theorem cp_45601 : a 45601 = 45475 := (run_spec 300 45301 89727 (by norm_num) cp_45301).trans (by decide +kernel)
theorem cp_45901 : a 45901 = 51983 := (run_spec 300 45601 45475 (by norm_num) cp_45601).trans (by decide +kernel)
theorem cp_46201 : a 46201 = 8011 := (run_spec 300 45901 51983 (by norm_num) cp_45901).trans (by decide +kernel)
theorem cp_46501 : a 46501 = 71013 := (run_spec 300 46201 8011 (by norm_num) cp_46201).trans (by decide +kernel)
theorem cp_46801 : a 46801 = 54359 := (run_spec 300 46501 71013 (by norm_num) cp_46501).trans (by decide +kernel)
theorem cp_47101 : a 47101 = 22887 := (run_spec 300 46801 54359 (by norm_num) cp_46801).trans (by decide +kernel)
theorem cp_47401 : a 47401 = 74109 := (run_spec 300 47101 22887 (by norm_num) cp_47101).trans (by decide +kernel)
theorem cp_47701 : a 47701 = 39727 := (run_spec 300 47401 74109 (by norm_num) cp_47401).trans (by decide +kernel)
theorem cp_48001 : a 48001 = 73649 := (run_spec 300 47701 39727 (by norm_num) cp_47701).trans (by decide +kernel)
theorem cp_48301 : a 48301 = 54649 := (run_spec 300 48001 73649 (by norm_num) cp_48001).trans (by decide +kernel)
theorem cp_48601 : a 48601 = 59049 := (run_spec 300 48301 54649 (by norm_num) cp_48301).trans (by decide +kernel)
theorem cp_48901 : a 48901 = 17511 := (run_spec 300 48601 59049 (by norm_num) cp_48601).trans (by decide +kernel)
theorem cp_49201 : a 49201 = 67533 := (run_spec 300 48901 17511 (by norm_num) cp_48901).trans (by decide +kernel)
theorem cp_49501 : a 49501 = 31813 := (run_spec 300 49201 67533 (by norm_num) cp_49201).trans (by decide +kernel)
theorem cp_49801 : a 49801 = 80131 := (run_spec 300 49501 31813 (by norm_num) cp_49501).trans (by decide +kernel)
theorem cp_50101 : a 50101 = 88749 := (run_spec 300 49801 80131 (by norm_num) cp_49801).trans (by decide +kernel)
theorem cp_50401 : a 50401 = 15219 := (run_spec 300 50101 88749 (by norm_num) cp_50101).trans (by decide +kernel)
theorem cp_50701 : a 50701 = 84113 := (run_spec 300 50401 15219 (by norm_num) cp_50401).trans (by decide +kernel)
theorem cp_51001 : a 51001 = 15487 := (run_spec 300 50701 84113 (by norm_num) cp_50701).trans (by decide +kernel)
theorem cp_51301 : a 51301 = 29807 := (run_spec 300 51001 15487 (by norm_num) cp_51001).trans (by decide +kernel)
theorem cp_51601 : a 51601 = 28531 := (run_spec 300 51301 29807 (by norm_num) cp_51301).trans (by decide +kernel)
theorem cp_51901 : a 51901 = 413 := (run_spec 300 51601 28531 (by norm_num) cp_51601).trans (by decide +kernel)
theorem cp_52201 : a 52201 = 92897 := (run_spec 300 51901 413 (by norm_num) cp_51901).trans (by decide +kernel)
theorem cp_52501 : a 52501 = 87055 := (run_spec 300 52201 92897 (by norm_num) cp_52201).trans (by decide +kernel)
theorem cp_52801 : a 52801 = 77945 := (run_spec 300 52501 87055 (by norm_num) cp_52501).trans (by decide +kernel)
theorem cp_53101 : a 53101 = 36659 := (run_spec 300 52801 77945 (by norm_num) cp_52801).trans (by decide +kernel)
theorem cp_53401 : a 53401 = 20995 := (run_spec 300 53101 36659 (by norm_num) cp_53101).trans (by decide +kernel)
theorem cp_53701 : a 53701 = 77589 := (run_spec 300 53401 20995 (by norm_num) cp_53401).trans (by decide +kernel)
theorem cp_54001 : a 54001 = 35881 := (run_spec 300 53701 77589 (by norm_num) cp_53701).trans (by decide +kernel)
theorem cp_54301 : a 54301 = 64841 := (run_spec 300 54001 35881 (by norm_num) cp_54001).trans (by decide +kernel)
theorem cp_54601 : a 54601 = 9963 := (run_spec 300 54301 64841 (by norm_num) cp_54301).trans (by decide +kernel)
theorem cp_54901 : a 54901 = 97947 := (run_spec 300 54601 9963 (by norm_num) cp_54601).trans (by decide +kernel)
theorem cp_55201 : a 55201 = 40971 := (run_spec 300 54901 97947 (by norm_num) cp_54901).trans (by decide +kernel)
theorem cp_55501 : a 55501 = 44237 := (run_spec 300 55201 40971 (by norm_num) cp_55201).trans (by decide +kernel)
theorem cp_55801 : a 55801 = 58587 := (run_spec 300 55501 44237 (by norm_num) cp_55501).trans (by decide +kernel)
theorem cp_56101 : a 56101 = 15595 := (run_spec 300 55801 58587 (by norm_num) cp_55801).trans (by decide +kernel)
theorem cp_56401 : a 56401 = 40163 := (run_spec 300 56101 15595 (by norm_num) cp_56101).trans (by decide +kernel)
theorem cp_56701 : a 56701 = 68171 := (run_spec 300 56401 40163 (by norm_num) cp_56401).trans (by decide +kernel)
theorem cp_57001 : a 57001 = 43055 := (run_spec 300 56701 68171 (by norm_num) cp_56701).trans (by decide +kernel)
theorem cp_57301 : a 57301 = 24351 := (run_spec 300 57001 43055 (by norm_num) cp_57001).trans (by decide +kernel)
theorem cp_57601 : a 57601 = 13001 := (run_spec 300 57301 24351 (by norm_num) cp_57301).trans (by decide +kernel)
theorem cp_57901 : a 57901 = 11011 := (run_spec 300 57601 13001 (by norm_num) cp_57601).trans (by decide +kernel)
theorem cp_58201 : a 58201 = 61323 := (run_spec 300 57901 11011 (by norm_num) cp_57901).trans (by decide +kernel)
theorem cp_58501 : a 58501 = 59403 := (run_spec 300 58201 61323 (by norm_num) cp_58201).trans (by decide +kernel)
theorem cp_58801 : a 58801 = 7507 := (run_spec 300 58501 59403 (by norm_num) cp_58501).trans (by decide +kernel)
theorem cp_59101 : a 59101 = 18851 := (run_spec 300 58801 7507 (by norm_num) cp_58801).trans (by decide +kernel)
theorem cp_59401 : a 59401 = 41499 := (run_spec 300 59101 18851 (by norm_num) cp_59101).trans (by decide +kernel)
theorem cp_59701 : a 59701 = 99301 := (run_spec 300 59401 41499 (by norm_num) cp_59401).trans (by decide +kernel)
theorem cp_60001 : a 60001 = 38313 := (run_spec 300 59701 99301 (by norm_num) cp_59701).trans (by decide +kernel)
theorem cp_60301 : a 60301 = 71217 := (run_spec 300 60001 38313 (by norm_num) cp_60001).trans (by decide +kernel)
theorem cp_60601 : a 60601 = 70309 := (run_spec 300 60301 71217 (by norm_num) cp_60301).trans (by decide +kernel)
theorem cp_60901 : a 60901 = 99527 := (run_spec 300 60601 70309 (by norm_num) cp_60601).trans (by decide +kernel)
theorem cp_61201 : a 61201 = 115323 := (run_spec 300 60901 99527 (by norm_num) cp_60901).trans (by decide +kernel)
theorem cp_61501 : a 61501 = 106113 := (run_spec 300 61201 115323 (by norm_num) cp_61201).trans (by decide +kernel)
theorem cp_61801 : a 61801 = 71555 := (run_spec 300 61501 106113 (by norm_num) cp_61501).trans (by decide +kernel)
theorem cp_62101 : a 62101 = 11481 := (run_spec 300 61801 71555 (by norm_num) cp_61801).trans (by decide +kernel)
theorem cp_62401 : a 62401 = 5425 := (run_spec 300 62101 11481 (by norm_num) cp_62101).trans (by decide +kernel)
theorem cp_62701 : a 62701 = 66947 := (run_spec 300 62401 5425 (by norm_num) cp_62401).trans (by decide +kernel)
theorem cp_63001 : a 63001 = 23225 := (run_spec 300 62701 66947 (by norm_num) cp_62701).trans (by decide +kernel)
theorem cp_63301 : a 63301 = 34535 := (run_spec 300 63001 23225 (by norm_num) cp_63001).trans (by decide +kernel)
theorem cp_63601 : a 63601 = 16801 := (run_spec 300 63301 34535 (by norm_num) cp_63301).trans (by decide +kernel)
theorem cp_63901 : a 63901 = 77401 := (run_spec 300 63601 16801 (by norm_num) cp_63601).trans (by decide +kernel)
theorem cp_64201 : a 64201 = 75469 := (run_spec 300 63901 77401 (by norm_num) cp_63901).trans (by decide +kernel)
theorem cp_64501 : a 64501 = 83647 := (run_spec 300 64201 75469 (by norm_num) cp_64201).trans (by decide +kernel)
theorem cp_64801 : a 64801 = 42071 := (run_spec 300 64501 83647 (by norm_num) cp_64501).trans (by decide +kernel)
theorem cp_65101 : a 65101 = 79157 := (run_spec 300 64801 42071 (by norm_num) cp_64801).trans (by decide +kernel)
theorem cp_65401 : a 65401 = 128947 := (run_spec 300 65101 79157 (by norm_num) cp_65101).trans (by decide +kernel)
theorem cp_65701 : a 65701 = 41247 := (run_spec 300 65401 128947 (by norm_num) cp_65401).trans (by decide +kernel)
theorem cp_66001 : a 66001 = 116601 := (run_spec 300 65701 41247 (by norm_num) cp_65701).trans (by decide +kernel)
theorem cp_66301 : a 66301 = 103411 := (run_spec 300 66001 116601 (by norm_num) cp_66001).trans (by decide +kernel)
theorem cp_66601 : a 66601 = 57049 := (run_spec 300 66301 103411 (by norm_num) cp_66301).trans (by decide +kernel)
theorem cp_66901 : a 66901 = 103561 := (run_spec 300 66601 57049 (by norm_num) cp_66601).trans (by decide +kernel)
theorem cp_67201 : a 67201 = 44487 := (run_spec 300 66901 103561 (by norm_num) cp_66901).trans (by decide +kernel)
theorem cp_67501 : a 67501 = 132521 := (run_spec 300 67201 44487 (by norm_num) cp_67201).trans (by decide +kernel)
theorem cp_67801 : a 67801 = 57939 := (run_spec 300 67501 132521 (by norm_num) cp_67501).trans (by decide +kernel)
theorem cp_68101 : a 68101 = 5651 := (run_spec 300 67801 57939 (by norm_num) cp_67801).trans (by decide +kernel)
theorem cp_68401 : a 68401 = 4279 := (run_spec 300 68101 5651 (by norm_num) cp_68101).trans (by decide +kernel)
theorem cp_68701 : a 68701 = 119557 := (run_spec 300 68401 4279 (by norm_num) cp_68401).trans (by decide +kernel)
theorem cp_69001 : a 69001 = 59727 := (run_spec 300 68701 119557 (by norm_num) cp_68701).trans (by decide +kernel)
theorem cp_69301 : a 69301 = 57619 := (run_spec 300 69001 59727 (by norm_num) cp_69001).trans (by decide +kernel)
theorem cp_69601 : a 69601 = 96869 := (run_spec 300 69301 57619 (by norm_num) cp_69301).trans (by decide +kernel)
theorem cp_69901 : a 69901 = 125359 := (run_spec 300 69601 96869 (by norm_num) cp_69601).trans (by decide +kernel)
theorem cp_70201 : a 70201 = 37551 := (run_spec 300 69901 125359 (by norm_num) cp_69901).trans (by decide +kernel)
theorem cp_70501 : a 70501 = 77097 := (run_spec 300 70201 37551 (by norm_num) cp_70201).trans (by decide +kernel)
theorem cp_70801 : a 70801 = 74349 := (run_spec 300 70501 77097 (by norm_num) cp_70501).trans (by decide +kernel)
theorem cp_71101 : a 71101 = 49283 := (run_spec 300 70801 74349 (by norm_num) cp_70801).trans (by decide +kernel)
theorem cp_71401 : a 71401 = 127107 := (run_spec 300 71101 49283 (by norm_num) cp_71101).trans (by decide +kernel)
theorem cp_71701 : a 71701 = 78503 := (run_spec 300 71401 127107 (by norm_num) cp_71401).trans (by decide +kernel)
theorem cp_72001 : a 72001 = 115791 := (run_spec 300 71701 78503 (by norm_num) cp_71701).trans (by decide +kernel)
theorem cp_72301 : a 72301 = 50685 := (run_spec 300 72001 115791 (by norm_num) cp_72001).trans (by decide +kernel)
theorem cp_72601 : a 72601 = 90839 := (run_spec 300 72301 50685 (by norm_num) cp_72301).trans (by decide +kernel)
theorem cp_72901 : a 72901 = 65287 := (run_spec 300 72601 90839 (by norm_num) cp_72601).trans (by decide +kernel)
theorem cp_73201 : a 73201 = 69711 := (run_spec 300 72901 65287 (by norm_num) cp_72901).trans (by decide +kernel)
theorem cp_73501 : a 73501 = 64663 := (run_spec 300 73201 69711 (by norm_num) cp_73201).trans (by decide +kernel)
theorem cp_73801 : a 73801 = 43145 := (run_spec 300 73501 64663 (by norm_num) cp_73501).trans (by decide +kernel)
theorem cp_74101 : a 74101 = 3729 := (run_spec 300 73801 43145 (by norm_num) cp_73801).trans (by decide +kernel)
theorem cp_74401 : a 74401 = 71455 := (run_spec 300 74101 3729 (by norm_num) cp_74101).trans (by decide +kernel)

end A208884Cert

open A208884Cert in
theorem OMA.solution : OMA.R_oeis_a208884_R1.H1 := by
  intro m hm hodd
  interval_cases m
  · exact absurd hodd (by decide)
  · exact ⟨1, by norm_num, (run_spec 0 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, by norm_num, (run_spec 1 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, by norm_num, (run_spec 12 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, by norm_num, (run_spec 3 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, by norm_num, (run_spec 5 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨75, by norm_num, (run_spec 74 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨22975, by norm_num, (run_spec 174 22801 7289 (by norm_num) cp_22801).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, by norm_num, (run_spec 10 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨15, by norm_num, (run_spec 14 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, by norm_num, (run_spec 9 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1417, by norm_num, (run_spec 216 1201 815 (by norm_num) cp_1201).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨37, by norm_num, (run_spec 36 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, by norm_num, (run_spec 16 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨12, by norm_num, (run_spec 11 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨573, by norm_num, (run_spec 272 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, by norm_num, (run_spec 18 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨16, by norm_num, (run_spec 15 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨49, by norm_num, (run_spec 48 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨28, by norm_num, (run_spec 27 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨227, by norm_num, (run_spec 226 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨34, by norm_num, (run_spec 33 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, by norm_num, (run_spec 17 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨26, by norm_num, (run_spec 25 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨31, by norm_num, (run_spec 30 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1371, by norm_num, (run_spec 170 1201 815 (by norm_num) cp_1201).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨20, by norm_num, (run_spec 19 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨41, by norm_num, (run_spec 40 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨36, by norm_num, (run_spec 35 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨8181, by norm_num, (run_spec 80 8101 12079 (by norm_num) cp_8101).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨339, by norm_num, (run_spec 38 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨38, by norm_num, (run_spec 37 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨30, by norm_num, (run_spec 29 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨40, by norm_num, (run_spec 39 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨207, by norm_num, (run_spec 206 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨43, by norm_num, (run_spec 42 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨70, by norm_num, (run_spec 69 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1113, by norm_num, (run_spec 212 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨91, by norm_num, (run_spec 90 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨235, by norm_num, (run_spec 234 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨32, by norm_num, (run_spec 31 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨63, by norm_num, (run_spec 62 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨203, by norm_num, (run_spec 202 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨50, by norm_num, (run_spec 49 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨60, by norm_num, (run_spec 59 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨103, by norm_num, (run_spec 102 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨48, by norm_num, (run_spec 47 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨189, by norm_num, (run_spec 188 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨42, by norm_num, (run_spec 41 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨421, by norm_num, (run_spec 120 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨57, by norm_num, (run_spec 56 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨74, by norm_num, (run_spec 73 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨98, by norm_num, (run_spec 97 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨65, by norm_num, (run_spec 64 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨259, by norm_num, (run_spec 258 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨11997, by norm_num, (run_spec 296 11701 6817 (by norm_num) cp_11701).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨155, by norm_num, (run_spec 154 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨44, by norm_num, (run_spec 43 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨54, by norm_num, (run_spec 53 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨199, by norm_num, (run_spec 198 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨67, by norm_num, (run_spec 66 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨209, by norm_num, (run_spec 208 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨205, by norm_num, (run_spec 204 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨46, by norm_num, (run_spec 45 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨95, by norm_num, (run_spec 94 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨215, by norm_num, (run_spec 214 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨4203, by norm_num, (run_spec 2 4201 8363 (by norm_num) cp_4201).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1001, by norm_num, (run_spec 100 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨153, by norm_num, (run_spec 152 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨29109, by norm_num, (run_spec 8 29101 6583 (by norm_num) cp_29101).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2213, by norm_num, (run_spec 112 2101 4123 (by norm_num) cp_2101).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨56, by norm_num, (run_spec 55 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨72, by norm_num, (run_spec 71 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨64, by norm_num, (run_spec 63 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨82, by norm_num, (run_spec 81 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨88, by norm_num, (run_spec 87 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨101, by norm_num, (run_spec 100 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2571, by norm_num, (run_spec 170 2401 1403 (by norm_num) cp_2401).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1769, by norm_num, (run_spec 268 1501 1167 (by norm_num) cp_1501).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨58, by norm_num, (run_spec 57 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨94, by norm_num, (run_spec 93 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2037, by norm_num, (run_spec 236 1801 2691 (by norm_num) cp_1801).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨74217, by norm_num, (run_spec 116 74101 3729 (by norm_num) cp_74101).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, by norm_num, (run_spec 112 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨92, by norm_num, (run_spec 91 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨132, by norm_num, (run_spec 131 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨66, by norm_num, (run_spec 65 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1511, by norm_num, (run_spec 10 1501 1167 (by norm_num) cp_1501).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨195, by norm_num, (run_spec 194 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨121, by norm_num, (run_spec 120 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨80, by norm_num, (run_spec 79 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨107, by norm_num, (run_spec 106 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1017, by norm_num, (run_spec 116 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨159, by norm_num, (run_spec 158 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨68, by norm_num, (run_spec 67 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨137, by norm_num, (run_spec 136 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨44041, by norm_num, (run_spec 240 43801 46575 (by norm_num) cp_43801).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨104, by norm_num, (run_spec 103 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2671, by norm_num, (run_spec 270 2401 1403 (by norm_num) cp_2401).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨115, by norm_num, (run_spec 114 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨84, by norm_num, (run_spec 83 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨100, by norm_num, (run_spec 99 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨7413, by norm_num, (run_spec 212 7201 7481 (by norm_num) cp_7201).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨709, by norm_num, (run_spec 108 601 575 (by norm_num) cp_601).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨469, by norm_num, (run_spec 168 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨90, by norm_num, (run_spec 89 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨123, by norm_num, (run_spec 122 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨411, by norm_num, (run_spec 110 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨117, by norm_num, (run_spec 116 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨112, by norm_num, (run_spec 111 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨941, by norm_num, (run_spec 40 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨359, by norm_num, (run_spec 58 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨96, by norm_num, (run_spec 95 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨763, by norm_num, (run_spec 162 601 575 (by norm_num) cp_601).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨6401, by norm_num, (run_spec 100 6301 3923 (by norm_num) cp_6301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨6913, by norm_num, (run_spec 12 6901 8055 (by norm_num) cp_6901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨655, by norm_num, (run_spec 54 601 575 (by norm_num) cp_601).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨120, by norm_num, (run_spec 119 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨151, by norm_num, (run_spec 150 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨191, by norm_num, (run_spec 190 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨5403, by norm_num, (run_spec 2 5401 4491 (by norm_num) cp_5401).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨126, by norm_num, (run_spec 125 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1183, by norm_num, (run_spec 282 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨273, by norm_num, (run_spec 272 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨222, by norm_num, (run_spec 221 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2891, by norm_num, (run_spec 190 2701 5185 (by norm_num) cp_2701).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨4105, by norm_num, (run_spec 204 3901 6829 (by norm_num) cp_3901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨102, by norm_num, (run_spec 101 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨106, by norm_num, (run_spec 105 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨141, by norm_num, (run_spec 140 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨174, by norm_num, (run_spec 173 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨230, by norm_num, (run_spec 229 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨943, by norm_num, (run_spec 42 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨4971, by norm_num, (run_spec 170 4801 727 (by norm_num) cp_4801).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨156, by norm_num, (run_spec 155 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨198, by norm_num, (run_spec 197 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨143, by norm_num, (run_spec 142 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨501, by norm_num, (run_spec 200 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨208, by norm_num, (run_spec 207 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨1049, by norm_num, (run_spec 148 901 1473 (by norm_num) cp_901).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨114, by norm_num, (run_spec 113 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨217, by norm_num, (run_spec 216 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨190, by norm_num, (run_spec 189 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨134, by norm_num, (run_spec 133 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨204, by norm_num, (run_spec 203 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨108, by norm_num, (run_spec 107 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨249, by norm_num, (run_spec 248 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨2457, by norm_num, (run_spec 56 2401 1403 (by norm_num) cp_2401).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨11689, by norm_num, (run_spec 288 11401 15643 (by norm_num) cp_11401).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨639, by norm_num, (run_spec 38 601 575 (by norm_num) cp_601).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨122, by norm_num, (run_spec 121 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨214, by norm_num, (run_spec 213 1 1 (by norm_num) cp_1).trans (by decide +kernel)⟩
  · exact absurd hodd (by decide)
  · exact ⟨331, by norm_num, (run_spec 30 301 547 (by norm_num) cp_301).trans (by decide +kernel)⟩
