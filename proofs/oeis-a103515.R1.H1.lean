import OMAReductions.R_oeis_a103515_R1
import Mathlib

namespace OMA.Sol_oeis_a103515_R1_H1

theorem nthq (j q : ℕ) (hq : Nat.Prime q) (hc : Nat.count Nat.Prime q = j) : Nat.nth Nat.Prime j = q := by
  rw [← hc]
  exact Nat.nth_count hq

end OMA.Sol_oeis_a103515_R1_H1

open OMA.Sol_oeis_a103515_R1_H1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a103515_R1.H1 := by
  intro k h1 h2
  interval_cases k
  · rw [show 2 - 1 = 1 from rfl, nthq 1 3 (by norm_num) (by decide), show primorial 3 = 6 by decide]
    exact ⟨0, by norm_num⟩
  · rw [show 3 - 1 = 2 from rfl, nthq 2 5 (by norm_num) (by decide), show primorial 5 = 30 by decide]
    exact ⟨0, by norm_num⟩
  · rw [show 4 - 1 = 3 from rfl, nthq 3 7 (by norm_num) (by decide), show primorial 7 = 210 by decide]
    exact ⟨1, by norm_num⟩
  · rw [show 5 - 1 = 4 from rfl, nthq 4 11 (by norm_num) (by decide), show primorial 11 = 2310 by decide]
    exact ⟨0, by norm_num⟩
  · rw [show 6 - 1 = 5 from rfl, nthq 5 13 (by norm_num) (by decide), show primorial 13 = 30030 by decide]
    exact ⟨0, by norm_num⟩
  · rw [show 7 - 1 = 6 from rfl, nthq 6 17 (by norm_num) (by decide), show primorial 17 = 510510 by decide]
    exact ⟨1, by norm_num⟩
  · rw [show 8 - 1 = 7 from rfl, nthq 7 19 (by norm_num) (by decide), show primorial 19 = 9699690 by decide]
    exact ⟨1, by norm_num⟩
  · rw [show 9 - 1 = 8 from rfl, nthq 8 23 (by norm_num) (by decide), show primorial 23 = 223092870 by decide]
    exact ⟨2, by norm_num⟩
  · rw [show 10 - 1 = 9 from rfl, nthq 9 29 (by norm_num) (by decide), show primorial 29 = 6469693230 by decide]
    exact ⟨3, by norm_num⟩
