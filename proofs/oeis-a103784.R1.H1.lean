import OMAReductions.R_oeis_a103784_R1

namespace OMA.F1A103784

open OMA.S_oeis_a103784

/-- `pr k = q` once `q` is prime and exactly `k - 1` primes lie below it. -/
theorem pr_val (k q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = k - 1) : pr k = q := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hq

theorem pr2 : pr 2 = 3 := pr_val 2 3 (by norm_num) (by decide +kernel)

theorem pr3 : pr 3 = 5 := pr_val 3 5 (by norm_num) (by decide +kernel)

theorem pr4 : pr 4 = 7 := pr_val 4 7 (by norm_num) (by decide +kernel)

theorem pr5 : pr 5 = 11 := pr_val 5 11 (by norm_num) (by decide +kernel)

theorem pr6 : pr 6 = 13 := pr_val 6 13 (by norm_num) (by decide +kernel)

theorem pr7 : pr 7 = 17 := pr_val 7 17 (by norm_num) (by decide +kernel)

theorem pr8 : pr 8 = 19 := pr_val 8 19 (by norm_num) (by decide +kernel)

theorem pr9 : pr 9 = 23 := pr_val 9 23 (by norm_num) (by decide +kernel)

theorem pr10 : pr 10 = 29 := pr_val 10 29 (by norm_num) (by decide +kernel)

theorem pm3 : primorial 3 = 6 := by decide +kernel

theorem pm5 : primorial 5 = 30 := by decide +kernel

theorem pm7 : primorial 7 = 210 := by decide +kernel

theorem pm11 : primorial 11 = 2310 := by decide +kernel

theorem pm13 : primorial 13 = 30030 := by decide +kernel

theorem pm17 : primorial 17 = 510510 := by decide +kernel

theorem pm19 : primorial 19 = 9699690 := by decide +kernel

theorem pm23 : primorial 23 = 223092870 := by decide +kernel

theorem pm29 : primorial 29 = 6469693230 := by decide +kernel

set_option maxRecDepth 200000 in
/-- Explicit multipliers `n` (`1, 1, 2, 1, 1, 2, 2, 3, 6` for `k = 2, …, 10`) give primes
`5, 29, 419, 2309, 30029, 1021019, 19399379, 669278609, 38818159379`. -/
theorem H1_holds : OMA.R_oeis_a103784_R1.H1 := by
  intro k hk2 hk10
  interval_cases k
  · exact ⟨1, by norm_num, by rw [pr2]; norm_num, by rw [pr2, pm3]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [pr3]; norm_num, by rw [pr3, pm5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr4]; norm_num, by rw [pr4, pm7]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [pr5]; norm_num, by rw [pr5, pm11]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [pr6]; norm_num, by rw [pr6, pm13]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr7]; norm_num, by rw [pr7, pm17]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr8]; norm_num, by rw [pr8, pm19]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [pr9]; norm_num, by rw [pr9, pm23]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [pr10]; norm_num, by rw [pr10, pm29]; norm_num⟩

end OMA.F1A103784

theorem OMA.solution : OMA.R_oeis_a103784_R1.H1 := OMA.F1A103784.H1_holds
