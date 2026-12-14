import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a185091_R2_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20001 : ∀ N : ℕ, 20001 ≤ N → N ≤ 20500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19991, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19963, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20011, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20011, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19997, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20023, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20029, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19979, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20023, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20021, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20047, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20021, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20029, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20051, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19997, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20071, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20071, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20021, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20029, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20063, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20089, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20089, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20063, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20101, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20107, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20113, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20063, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20129, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20123, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20107, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20129, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20143, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20149, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20149, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20147, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20161, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20161, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20147, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20147, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20177, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20173, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20183, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20143, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20177, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20183, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20107, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20201, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20173, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20183, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20201, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20173, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20219, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20233, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20233, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20143, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20177, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20143, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20249, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20269, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20269, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20219, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20143, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20261, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20287, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20287, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20287, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20261, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20287, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20297, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20269, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20287, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20297, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20323, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20297, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20341, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20347, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20353, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20359, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20359, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20357, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20231, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20359, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20369, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20353, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20327, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20389, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20327, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20393, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20407, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20389, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20411, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20407, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20393, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20431, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20369, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20443, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20443, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20441, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20353, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20399, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20443, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20441, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20389, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20411, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20443, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20441, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20479, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20477, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20389, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20483, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20501 : ∀ N : ℕ, 20501 ≤ N → N ≤ 21000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨20479, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20477, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20389, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20483, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20509, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20509, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20507, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20521, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20521, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20521, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20507, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20533, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20533, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20507, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20477, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20551, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20551, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20563, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20563, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20533, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20543, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20563, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20533, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20507, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20599, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20599, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20611, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20611, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20593, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20543, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20593, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20641, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20641, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20639, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20611, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20441, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20641, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20639, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20641, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20663, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20599, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20549, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20681, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20663, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20611, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20681, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20663, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20611, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20693, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20707, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20707, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20707, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20693, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20719, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20719, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20731, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20731, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20717, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20749, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20753, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20749, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20773, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20773, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20771, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20753, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20771, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20773, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20771, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20809, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20809, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20807, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20789, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20809, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20807, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20753, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20809, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20807, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20743, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20789, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20849, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20771, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20857, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20857, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20807, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20731, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20849, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20807, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20873, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20887, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20887, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20873, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20899, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20899, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20897, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20857, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20903, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20899, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20897, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20903, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20929, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20929, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20903, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20921, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20947, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20947, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20921, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20897, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20929, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20963, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20959, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20921, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20983, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20983, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20981, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20857, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21001 : ∀ N : ℕ, 21001 ≤ N → N ≤ 21500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨20963, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21001, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21001, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21001, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20939, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21019, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21017, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21031, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21031, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21017, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21013, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21023, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21031, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21017, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21013, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21023, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21067, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21067, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21067, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21017, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21061, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21059, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21067, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21017, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21059, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21067, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21089, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21023, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21101, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21061, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21121, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21121, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21107, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21031, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21101, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21139, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21089, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21143, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21157, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21157, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21163, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21169, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21169, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21169, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21143, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21179, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21149, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21187, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21193, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21193, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21191, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21187, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21149, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21149, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21221, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21191, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21221, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21193, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21227, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21211, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21221, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21247, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21247, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21221, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21169, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21227, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21247, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21149, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21191, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21277, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21283, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21283, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21269, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21277, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21227, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21283, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21269, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21277, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21227, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21319, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21317, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21313, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21323, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21319, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21317, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21323, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21341, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21313, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21347, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21319, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21341, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21313, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21347, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21319, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21341, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21379, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21377, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21397, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21383, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21401, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21397, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21407, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21401, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21397, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21419, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21433, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21433, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21419, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21391, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21377, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21433, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21419, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21379, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21401, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21433, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21407, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21401, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21433, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21467, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21481, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21487, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21501 : ∀ N : ℕ, 21501 ≤ N → N ≤ 22000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21499, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21377, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21493, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21503, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21517, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21523, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21529, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21529, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21503, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21523, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21521, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21529, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21491, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21523, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21521, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21559, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21557, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21563, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21577, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21577, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21563, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21589, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21589, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21589, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21587, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21601, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21601, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21599, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21613, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21611, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21523, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21617, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21613, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21611, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21559, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21617, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21613, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21611, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21649, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21649, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21647, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21661, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21661, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21647, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21673, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21673, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21647, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21617, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21673, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21683, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21559, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21617, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21683, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21499, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21701, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21683, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21559, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21713, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21727, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21727, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21739, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21737, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21751, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21757, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21757, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21683, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21737, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21751, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21773, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21787, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21787, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21773, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21799, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21773, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21757, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21803, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21817, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21803, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21799, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21821, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21817, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21803, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21841, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21841, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21839, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21821, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21859, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21737, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21871, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21871, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21821, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21863, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21871, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21881, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21863, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21871, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21893, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21817, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21851, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21893, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21841, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21911, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21871, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21893, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21911, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21937, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21943, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21943, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21929, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21937, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21839, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21961, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21961, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21961, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21911, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21943, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21893, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21911, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21943, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21977, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21991, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21991, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22001 : ∀ N : ℕ, 22001 ≤ N → N ≤ 22500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨21997, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22003, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22003, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21977, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21863, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22003, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22013, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22027, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22027, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22013, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22039, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22037, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22051, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22051, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22037, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22063, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22067, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22037, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22067, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22079, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22073, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21997, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22079, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22093, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22093, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22091, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22063, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22073, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22111, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22111, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22109, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22123, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22129, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22129, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22079, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22123, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22133, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22147, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22153, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22159, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22157, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22171, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22171, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22157, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22153, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22067, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22189, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22079, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22171, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22193, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22189, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22091, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22171, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22193, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22189, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22091, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22171, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22193, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22091, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22159, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22229, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22189, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22091, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22229, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22153, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22247, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22229, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22189, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22259, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22279, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22279, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22291, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22291, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22291, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22273, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22193, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22273, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22307, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22129, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22307, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22343, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22349, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22273, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22343, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22369, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22369, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22367, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22381, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22381, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22367, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22277, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22397, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22303, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22409, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22381, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22291, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22409, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22367, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22441, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22441, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22453, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22453, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22447, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22433, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22447, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22469, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22483, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22483, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22481, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22453, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22501 : ∀ N : ℕ, 22501 ≤ N → N ≤ 23000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨22367, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22501, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22501, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22391, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22481, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22501, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22511, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22483, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22469, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22531, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22531, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22481, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22543, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22549, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22549, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22367, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22543, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22541, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22573, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22573, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22571, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22567, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22469, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22573, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22571, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22567, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22541, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22573, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22571, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22567, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22541, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22367, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22621, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22621, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22619, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22543, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22613, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22639, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22639, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22637, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22651, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22651, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22651, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22637, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22621, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22643, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22669, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22669, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22643, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22613, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22669, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22679, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22637, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22691, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22717, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22691, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22721, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22717, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22727, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22741, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22741, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22739, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22721, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22741, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22751, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22651, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22709, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22769, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22751, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22777, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22777, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22783, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22769, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22777, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22787, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22783, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22769, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22811, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22697, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22811, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22817, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22777, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22811, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22817, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22741, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22811, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22817, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22787, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22861, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22861, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22859, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22853, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22871, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22877, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22861, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22871, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22807, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22877, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22871, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22901, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22861, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22921, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22921, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22907, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22639, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22901, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22907, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22937, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22921, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22943, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22783, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22937, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22963, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22961, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22943, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22963, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22973, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22777, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22907, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22993, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23001 : ∀ N : ℕ, 23001 ≤ N → N ≤ 23500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨22993, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22943, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22973, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23011, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23017, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23021, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23003, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23029, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23041, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23041, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23041, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23039, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23053, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23059, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23057, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23071, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23071, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23057, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23081, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23063, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23081, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23053, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23087, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23081, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23053, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23099, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23071, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23081, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23099, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23071, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23131, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23131, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23117, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23143, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23143, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23117, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23053, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23099, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23081, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23167, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23167, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23173, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23159, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23167, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23117, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23159, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23197, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23203, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23209, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23209, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23159, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23203, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23201, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23227, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23227, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23201, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23209, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23159, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23227, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23189, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23251, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23201, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23209, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23063, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23269, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23269, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23159, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23279, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23201, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23269, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23279, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23291, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23251, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23297, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23311, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23311, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23297, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23291, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23333, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23339, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23311, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23333, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23339, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23311, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23357, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23371, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23371, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23371, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23369, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23327, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23371, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23369, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23339, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23369, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23399, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23371, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23357, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23417, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23399, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23371, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23417, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23431, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23417, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23269, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23327, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23417, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23447, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23459, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23333, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23293, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23459, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23473, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23473, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23459, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23431, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23417, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23473, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23459, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23501 : ∀ N : ℕ, 23501 ≤ N → N ≤ 24000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨23497, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23497, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23447, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23509, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23509, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23459, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23431, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23369, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23509, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23459, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23417, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23539, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23539, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23539, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23537, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23531, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23557, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23557, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23563, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23561, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23557, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23567, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23581, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23581, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23581, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23567, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23599, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23549, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23609, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23603, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23599, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23609, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23623, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23623, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23629, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23623, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23633, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23629, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23627, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23623, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23633, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23629, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23627, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23633, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23671, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23677, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23677, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23663, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23689, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23689, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23689, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23687, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23671, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23669, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23689, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23687, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23671, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23633, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23719, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23719, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23669, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23689, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23663, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23719, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23669, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23743, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23741, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23761, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23767, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23773, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23773, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23747, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23767, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23753, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23663, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23767, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23747, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23767, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23801, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23747, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23819, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23813, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23827, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23833, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23831, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23827, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23813, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23833, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23831, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23857, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23857, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23831, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23869, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23819, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23873, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23887, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23893, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23899, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23899, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23899, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23873, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23911, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23917, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23917, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23917, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23627, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23929, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23929, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23879, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23911, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23909, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23929, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23879, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23911, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23873, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23879, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23911, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23957, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23971, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23977, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23831, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23971, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23981, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨23993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24001 : ∀ N : ℕ, 24001 ≤ N → N ≤ 24500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨23879, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24001, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24001, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24007, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24007, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24007, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23993, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24019, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23993, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24023, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24019, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24029, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24043, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24049, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24049, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24023, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24061, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23879, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23993, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24071, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24077, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24091, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24103, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24109, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24121, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24121, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24107, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24133, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24137, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24107, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24103, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24137, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24151, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24151, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24137, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24133, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24107, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24169, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24169, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24169, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24107, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24181, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24181, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24179, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24151, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24137, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24179, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24197, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24181, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24203, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24103, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24197, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24223, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24229, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24229, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24203, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24239, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24113, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24197, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24229, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24197, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24229, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24197, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24281, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24181, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24239, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24281, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24229, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24223, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24281, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24317, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24251, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24337, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24337, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24203, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24247, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24337, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24239, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24337, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24359, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24373, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24379, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24379, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24391, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24373, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24371, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24407, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24421, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24421, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24419, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24391, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24413, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24439, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24413, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24421, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24443, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24439, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24329, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24421, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24443, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24469, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24443, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24481, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24481, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24419, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24439, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24473, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24501 : ∀ N : ℕ, 24501 ≤ N → N ≤ 25000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24499, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24499, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24473, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24443, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24443, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24509, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24527, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24499, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24533, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24547, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24533, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24551, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24547, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24533, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24571, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24571, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24509, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24481, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24551, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24571, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24533, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24527, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24571, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24551, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24611, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24623, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24631, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24631, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24509, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24481, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24623, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24631, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24517, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24623, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24659, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24469, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24659, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24671, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24677, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24691, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24697, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24683, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24709, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24709, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24683, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24691, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24709, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24671, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24733, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24733, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24683, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24691, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24677, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24683, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24547, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24749, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24763, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24749, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24733, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24781, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24781, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24793, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24799, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24799, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24749, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24683, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24799, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24809, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24799, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24821, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24793, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24841, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24847, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24821, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24859, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24859, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24809, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24841, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24851, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24877, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24877, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24851, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24889, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24889, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24859, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24821, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24907, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24907, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24593, 163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24917, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24889, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24923, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24919, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24917, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24943, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24943, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24917, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24923, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24943, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24953, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24967, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24953, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24977, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24989, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24971, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25001 : ∀ N : ℕ, 25001 ≤ N → N ≤ 25500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨24979, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24989, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24889, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24971, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24989, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24767, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25013, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24889, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24971, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25033, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25031, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24967, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25037, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25033, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25031, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25057, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25057, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25031, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25037, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24923, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨24979, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25073, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25087, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25087, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25073, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25031, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25087, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25097, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25111, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25117, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨24971, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25121, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25117, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25127, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25111, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25121, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25147, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25153, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25153, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25127, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25097, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25171, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25171, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25169, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25189, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25189, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25163, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25169, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25189, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25127, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25183, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25097, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25219, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25219, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25169, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25163, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25237, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25243, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25229, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25247, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25261, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25261, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25247, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25243, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25253, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25261, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25247, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25243, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25253, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25261, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25163, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25243, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25229, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25303, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25309, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25309, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25321, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25321, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25307, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25303, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25301, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25339, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25229, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25343, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25343, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25349, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25367, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25339, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25373, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25367, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25373, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25391, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25303, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25373, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25411, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25411, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25409, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25423, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25423, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25409, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25367, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25409, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25453, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25439, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25469, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25453, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25463, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25469, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25453, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25501 : ∀ N : ℕ, 25501 ≤ N → N ≤ 26000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨25463, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25469, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25453, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25439, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25457, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25357, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25463, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25469, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25453, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25523, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25537, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25523, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25541, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25537, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25523, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25561, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25561, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25561, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25439, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25471, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25541, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25579, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25577, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25589, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25583, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25579, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25589, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25603, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25609, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25609, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25609, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25583, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25621, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25621, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25439, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25633, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25639, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25639, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25589, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25633, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25643, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25657, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25643, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25601, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25673, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25657, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25679, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25693, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25679, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25673, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25693, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25703, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25717, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25717, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25703, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25639, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25673, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25703, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25741, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25747, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25747, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25733, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25733, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25771, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25771, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25589, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25741, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25763, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25771, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25733, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25763, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25801, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25801, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25799, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25771, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25793, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25819, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25819, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25819, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25793, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25801, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25799, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25819, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25589, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25763, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25849, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25849, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25849, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25847, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25819, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25841, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25867, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25873, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25873, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25847, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25867, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25733, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25763, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25867, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25889, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25903, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25903, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25889, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25847, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25913, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25873, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25919, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25933, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25939, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25913, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25951, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25951, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25951, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25889, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25933, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25943, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25969, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25969, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25969, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25943, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25981, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25981, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25931, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25951, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25913, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26001 : ∀ N : ℕ, 26001 ≤ N → N ≤ 26500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25999, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25999, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25981, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26003, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26017, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26021, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26003, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26029, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26003, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26041, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26041, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26041, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25931, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26053, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26053, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26003, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25951, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25997, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26053, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26003, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨25999, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26021, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26083, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26021, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26053, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25943, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26021, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26107, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26113, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26119, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26119, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25997, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26113, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26111, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26119, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26021, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26111, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26119, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26141, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26099, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26161, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26161, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26111, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26153, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26171, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26177, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26183, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26119, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26189, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26203, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26209, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26209, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26183, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26203, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26189, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26227, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26227, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26177, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26183, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26227, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26237, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26251, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26249, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26263, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26263, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26261, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26161, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26263, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26261, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26209, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26293, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26263, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26297, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26183, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26317, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26251, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26317, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26321, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26347, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26347, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26321, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26339, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26347, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26357, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26371, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26371, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26371, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26357, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26293, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26267, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26387, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26357, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26387, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26393, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26407, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26407, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26417, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26399, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26417, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26437, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26437, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26423, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26449, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26449, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26423, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26459, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26393, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26449, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26431, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26417, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26479, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26479, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26417, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26501 : ∀ N : ℕ, 26501 ≤ N → N ≤ 27000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨26497, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26423, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26479, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26501, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26479, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26513, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26497, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26479, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26513, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26539, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26539, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26539, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26513, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26497, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26423, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26557, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26557, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26561, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26423, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26539, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26561, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26539, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26573, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26557, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26459, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26591, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26573, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26591, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26431, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26597, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26557, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26591, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26539, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26597, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26449, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26591, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26597, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26641, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26647, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26647, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26633, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26641, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26627, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26647, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26633, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26591, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26647, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26683, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26681, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26687, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26701, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26701, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26699, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26713, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26711, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26731, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26737, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26737, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26737, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26723, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26731, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26729, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26737, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26723, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26729, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26737, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26731, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26717, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26777, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26759, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26777, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26737, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26783, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26683, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26777, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26783, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26731, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26801, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26783, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26821, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26821, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26759, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26813, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26849, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26783, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26839, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26849, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26863, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26863, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26861, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26833, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26759, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26881, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26881, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26879, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26893, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26893, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26891, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26849, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26893, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26903, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26863, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26861, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26903, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26921, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26893, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26927, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26863, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26921, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26947, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26953, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26959, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26849, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26953, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26951, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26959, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26921, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26951, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26981, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27001 : ∀ N : ℕ, 27001 ≤ N → N ≤ 27500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨26987, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26959, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26993, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26953, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26987, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26993, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27011, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26947, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27017, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27031, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27031, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27017, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27043, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27043, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27017, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26953, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26987, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27067, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27067, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27073, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27059, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27067, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27091, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27091, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27103, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27103, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26993, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27127, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27127, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27107, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27143, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27127, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27143, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27127, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27017, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27073, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27143, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27179, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26993, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27179, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27191, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27127, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27197, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27197, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27109, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27191, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27211, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27197, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27073, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27179, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27239, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27253, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27259, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27259, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27197, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27271, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27271, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27277, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27283, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27283, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27281, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27277, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27239, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27281, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27277, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27299, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27283, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27281, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27277, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27299, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27283, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27197, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27299, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27337, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27337, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27191, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27271, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27329, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27337, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27299, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27361, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27361, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27367, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27367, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27077, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27361, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27299, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27367, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27329, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27361, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27239, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27397, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27397, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27191, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27409, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27409, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27407, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27367, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27281, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27427, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27281, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27431, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27427, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27437, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27431, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27457, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27457, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27431, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27427, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27449, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27457, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27407, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27481, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27437, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27501 : ∀ N : ℕ, 27501 ≤ N → N ≤ 28000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27481, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27479, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27449, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27479, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27509, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27481, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27407, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27529, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27529, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27527, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27539, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27437, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27551, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27509, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27551, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27487, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27509, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27583, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27581, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27539, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27583, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27581, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27529, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27551, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27581, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27611, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27583, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27617, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27631, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27631, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27617, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27541, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27611, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27617, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27631, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27653, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27529, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27673, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27673, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27631, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27653, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27691, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27691, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27701, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27697, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27691, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27701, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27697, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27647, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27733, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27737, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27751, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27751, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27749, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27763, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27749, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27779, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27773, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27733, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27779, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27793, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27799, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27773, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27803, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27817, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27823, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27809, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27817, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27827, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27823, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27809, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27847, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27773, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27817, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27851, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27847, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27809, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27817, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27851, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27847, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27809, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27883, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27883, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27809, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27827, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27901, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27901, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27851, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27883, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27893, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27919, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27917, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27901, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27851, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27919, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27917, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27943, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27941, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27947, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27961, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27961, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27967, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27967, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27953, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27961, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27947, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27953, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27961, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27983, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28001 : ∀ N : ℕ, 28001 ≤ N → N ≤ 28500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨27997, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28001, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27983, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27967, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28001, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27997, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27983, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28001, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28027, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28027, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28001, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨27997, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28031, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28027, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27917, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28051, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28057, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28057, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28031, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28069, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28069, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28019, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28081, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28081, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28087, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28087, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27953, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28099, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28099, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28097, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28111, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28111, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28123, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28123, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28081, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28019, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28123, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28069, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28031, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28097, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28081, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28151, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28081, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28163, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28123, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28183, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28181, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28081, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28163, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28201, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28201, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28151, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28181, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28109, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28211, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28229, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28201, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28211, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28229, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28201, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨27983, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28229, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28069, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28211, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28219, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28001, 139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28279, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28279, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28277, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28283, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28297, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28297, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28283, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28309, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28309, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28289, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28309, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28319, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28279, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28277, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28309, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28319, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28183, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28289, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28351, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28351, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28351, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28349, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28309, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28307, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28351, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28349, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28297, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28319, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28351, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28349, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28387, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28387, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28393, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28393, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28319, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28403, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28349, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28411, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28411, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28409, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28393, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28403, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28429, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28403, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28433, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28447, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28433, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28429, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28439, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28433, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28429, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28463, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28477, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28463, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28447, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28433, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28501 : ∀ N : ℕ, 28501 ≤ N → N ≤ 29000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨28463, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28493, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28477, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28513, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28499, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28447, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28517, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28513, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28499, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28537, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28463, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28549, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28549, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28547, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28541, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28549, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28559, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28573, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28579, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28579, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28517, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28591, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28591, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28597, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28603, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28541, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28597, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28621, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28627, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28517, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28621, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28631, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28517, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28643, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28663, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28669, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28669, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28643, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28663, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28661, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28687, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28661, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28643, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28711, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28711, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28711, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28697, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28723, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28729, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28703, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28723, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28661, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28729, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28631, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28753, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28759, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28697, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28771, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28771, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28697, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28753, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28751, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28789, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28643, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28771, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28793, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28807, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28813, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28751, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28807, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28813, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28751, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28837, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28837, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28843, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28843, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28837, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28703, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28793, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28867, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28879, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28879, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28837, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28871, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28879, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28871, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28909, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28909, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28909, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28859, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28921, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28927, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28933, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28933, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28871, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28927, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28817, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28949, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28871, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28927, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28949, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28961, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28751, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28927, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28961, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28933, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28859, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28961, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28933, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28979, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28879, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28961, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29001 : ∀ N : ℕ, 29001 ≤ N → N ≤ 29500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28921, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28979, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨28927, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28949, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨28979, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29017, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29023, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29027, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29021, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29023, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29033, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29017, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29027, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29023, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29033, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29059, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29033, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29017, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29063, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29077, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29077, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29063, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29059, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29033, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29077, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29063, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29101, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29101, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29027, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29059, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29033, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29101, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29063, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29009, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29131, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29137, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29137, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29137, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29123, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29129, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29147, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29131, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29153, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29167, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29167, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29179, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29179, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29179, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29153, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29191, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29191, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29129, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29147, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29209, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29209, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29207, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29221, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29221, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29221, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29207, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29201, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29221, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29231, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29129, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29251, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29201, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29221, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29243, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29269, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29269, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29243, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29251, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29201, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29287, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29287, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29287, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29153, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29243, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29297, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29311, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29311, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29297, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29269, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29303, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29297, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29333, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29347, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29347, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29333, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29269, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29339, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29363, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29333, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29269, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29363, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29347, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29297, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29383, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29389, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29389, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29387, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29401, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29401, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29399, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29333, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29401, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29411, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29297, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29423, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29437, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29443, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29443, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29429, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29423, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29443, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29453, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29437, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29411, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29423, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29453, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29483, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29501 : ∀ N : ℕ, 29501 ≤ N → N ≤ 30000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨29443, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29429, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29483, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29347, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29501, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29483, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29443, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29501, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29527, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29501, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29531, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29527, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29537, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29531, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29527, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29537, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29473, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29531, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29569, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29567, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29581, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29581, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29587, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29587, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29573, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29599, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29599, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29573, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29611, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29611, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29537, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29581, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29567, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29629, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29567, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29641, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29641, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29567, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29611, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29633, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29641, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29531, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29633, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29671, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29671, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29669, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29641, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29663, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29669, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29629, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29567, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29633, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29663, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29641, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29723, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29717, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29723, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29671, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29741, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29723, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29761, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29761, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29753, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29761, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29759, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29753, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29759, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29683, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29803, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29803, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29789, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29761, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29759, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29819, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29789, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29629, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29819, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29837, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29819, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29803, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29837, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29851, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29851, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29837, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29863, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29837, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29867, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29881, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29881, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29879, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29863, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29873, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29881, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29879, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29863, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29873, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29881, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29879, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29917, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29917, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29867, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29917, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29927, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29863, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29947, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29947, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29959, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29837, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29917, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29819, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29959, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29983, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29989, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29989, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29989, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a185091_R2_H1_R1_H2

open OMA.Sol_oeis_a185091_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H2 := by
  intro N h1 h2 x0 x1
  by_cases c20001 : N ≤ 20500
  · exact C20001 N (by omega) c20001 x0 x1
  by_cases c20501 : N ≤ 21000
  · exact C20501 N (by omega) c20501 x0 x1
  by_cases c21001 : N ≤ 21500
  · exact C21001 N (by omega) c21001 x0 x1
  by_cases c21501 : N ≤ 22000
  · exact C21501 N (by omega) c21501 x0 x1
  by_cases c22001 : N ≤ 22500
  · exact C22001 N (by omega) c22001 x0 x1
  by_cases c22501 : N ≤ 23000
  · exact C22501 N (by omega) c22501 x0 x1
  by_cases c23001 : N ≤ 23500
  · exact C23001 N (by omega) c23001 x0 x1
  by_cases c23501 : N ≤ 24000
  · exact C23501 N (by omega) c23501 x0 x1
  by_cases c24001 : N ≤ 24500
  · exact C24001 N (by omega) c24001 x0 x1
  by_cases c24501 : N ≤ 25000
  · exact C24501 N (by omega) c24501 x0 x1
  by_cases c25001 : N ≤ 25500
  · exact C25001 N (by omega) c25001 x0 x1
  by_cases c25501 : N ≤ 26000
  · exact C25501 N (by omega) c25501 x0 x1
  by_cases c26001 : N ≤ 26500
  · exact C26001 N (by omega) c26001 x0 x1
  by_cases c26501 : N ≤ 27000
  · exact C26501 N (by omega) c26501 x0 x1
  by_cases c27001 : N ≤ 27500
  · exact C27001 N (by omega) c27001 x0 x1
  by_cases c27501 : N ≤ 28000
  · exact C27501 N (by omega) c27501 x0 x1
  by_cases c28001 : N ≤ 28500
  · exact C28001 N (by omega) c28001 x0 x1
  by_cases c28501 : N ≤ 29000
  · exact C28501 N (by omega) c28501 x0 x1
  by_cases c29001 : N ≤ 29500
  · exact C29001 N (by omega) c29001 x0 x1
  exact C29501 N (by omega) h2 x0 x1
