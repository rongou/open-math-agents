import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a185091_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10002 : ∀ N : ℕ, 10002 ≤ N → N ≤ 10501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨9941, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨9973, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9923, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10009, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10009, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10007, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨9967, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9941, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10009, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10007, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨9931, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9833, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10039, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10037, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10009, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9923, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10039, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10037, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10007, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10069, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10069, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10067, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10079, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10061, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10069, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10079, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10093, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10099, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10037, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10111, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10111, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10061, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10093, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10103, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10111, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10061, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10103, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10141, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10141, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10139, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10133, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10133, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10169, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10163, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10177, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10163, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10159, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10181, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10163, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10159, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10193, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10177, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10151, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10193, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10177, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10211, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10193, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10177, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10223, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10159, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10181, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10243, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10193, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10247, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10253, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10273, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10271, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10267, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10253, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10271, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10267, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10289, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10303, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10303, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10301, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10259, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10321, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10321, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10271, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10333, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10331, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10333, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10343, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10357, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10357, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10343, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10369, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10369, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10343, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10303, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10313, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10369, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10331, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10337, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10399, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10399, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10337, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10369, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10391, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10399, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10337, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10369, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10391, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10429, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10427, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10399, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10433, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10429, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10427, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10453, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10459, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10459, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10453, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10463, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10477, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10463, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10457, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10477, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10487, 7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10502 : ∀ N : ℕ, 10502 ≤ N → N ≤ 11001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10501, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10501, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10513, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10513, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10499, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10303, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10457, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10531, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10531, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10529, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10513, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10487, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10531, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10529, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10513, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10499, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10529, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10567, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10457, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10501, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10559, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10567, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10529, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10589, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10559, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10597, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10487, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10601, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10567, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10627, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10639, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10639, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10639, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10651, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10651, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10663, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10657, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10663, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10613, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10657, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10691, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10687, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10589, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10711, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10711, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10711, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10709, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10723, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10667, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10733, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10729, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10739, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10753, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10753, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10739, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10723, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10733, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10771, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10771, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10709, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10667, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10789, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10789, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10739, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10781, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10789, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10799, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10771, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10781, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10789, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10799, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10771, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10709, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10831, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10837, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10837, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10837, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10691, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10781, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10847, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10861, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10867, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10867, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10853, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10861, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10859, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10853, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10891, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10891, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10889, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10903, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10909, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10909, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10909, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10883, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10903, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10889, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10909, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10859, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10903, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10853, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10939, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10939, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10937, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10949, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10883, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10957, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10957, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10883, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10939, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10949, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10859, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10973, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10987, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10993, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11002 : ∀ N : ℕ, 11002 ≤ N → N ≤ 11501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨10993, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10979, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10973, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10993, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11003, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10987, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10949, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10993, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11003, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11027, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10973, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10993, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10987, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10973, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11047, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11047, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10973, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11059, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11059, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11057, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11071, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11071, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11069, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11069, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11087, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11083, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11093, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨10993, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11087, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11113, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11119, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11119, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11117, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11113, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11087, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11149, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11149, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11087, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11161, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11161, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11159, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11171, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11177, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11173, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11171, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11197, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11197, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11171, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11177, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11213, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11159, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11213, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11197, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11171, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11131, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11213, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11239, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11239, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11213, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11257, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11243, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11251, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11261, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11243, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11279, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11273, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11287, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11287, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11287, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11273, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11299, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11299, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11273, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11311, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11317, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11243, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11329, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11329, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11279, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11311, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11321, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11329, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11279, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11353, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11353, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11351, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11311, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11213, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11351, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11299, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11369, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11383, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11383, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11369, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11279, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11353, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11399, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11329, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11411, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11353, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11423, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11437, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11443, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11437, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11447, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11443, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11467, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11437, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11471, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11369, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11491, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11497, 2, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11502 : ∀ N : ℕ, 11502 ≤ N → N ≤ 12001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨11497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11503, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11503, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11489, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11497, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11483, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11519, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11489, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11527, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11527, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11393, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11497, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11519, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11527, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11489, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11551, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11551, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11549, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11353, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11483, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11551, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11549, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11497, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11519, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11549, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11587, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11587, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11597, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11593, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11617, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11483, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11587, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11621, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11587, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11633, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11617, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11551, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11633, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11587, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11657, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11617, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11519, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11677, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11681, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11483, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11689, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11689, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11689, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11579, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11701, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11701, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11699, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11551, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11681, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11719, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11719, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11731, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11731, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11717, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11743, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11743, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11717, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11701, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11699, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11743, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11681, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11689, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11699, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11743, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11717, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11779, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11779, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11777, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11783, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11779, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11783, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11801, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11807, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11821, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11827, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11813, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11833, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11831, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11839, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11801, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11863, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11813, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11833, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11867, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11863, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11813, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11887, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11887, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11813, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11897, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11867, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11897, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11909, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11903, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11887, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11909, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11923, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11909, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11927, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11941, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11941, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11939, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11953, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11959, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11933, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11971, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11971, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11969, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11927, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11981, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11953, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11987, 7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12002 : ∀ N : ℕ, 12002 ≤ N → N ≤ 12501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11971, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11981, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12007, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12007, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11981, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11941, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12011, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12007, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11969, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11953, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12011, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12037, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12043, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12049, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12049, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11987, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12043, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12041, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12049, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12011, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12073, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12073, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12071, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12043, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11969, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12073, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12071, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12071, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12109, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12113, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12109, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12119, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12043, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12113, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12109, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12119, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12113, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12143, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12157, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12157, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12163, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12163, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12161, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12157, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12143, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12163, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12161, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12157, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12119, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12163, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12161, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12143, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12197, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12197, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12109, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12203, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12197, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12157, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12227, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12239, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12253, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12253, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12263, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12197, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12263, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12277, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12263, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12289, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12289, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12263, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12301, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12301, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12251, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12211, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12281, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12301, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12263, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12269, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12323, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12163, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12329, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12343, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12329, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12301, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12343, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12329, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12289, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12373, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12379, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12379, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12377, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12391, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12377, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12409, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12421, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12421, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12433, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12323, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12391, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12437, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12451, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12457, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12457, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12451, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12437, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12347, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12473, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12487, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12473, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12502 : ∀ N : ℕ, 12502 ≤ N → N ≤ 13001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨12497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12491, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12497, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12511, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12517, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12517, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12503, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12497, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12517, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12527, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12547, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12553, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12553, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12539, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12547, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12497, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12539, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12577, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12589, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12589, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12589, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12539, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12601, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12601, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12539, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12613, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12619, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12619, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12569, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12613, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12611, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12611, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12641, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12647, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12659, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12653, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12637, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12659, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12653, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12637, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12671, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12583, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12653, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12689, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12671, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12703, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12703, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12689, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12659, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12721, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12721, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12671, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12703, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12713, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12721, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12743, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12757, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12763, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12763, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12713, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12757, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12743, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12781, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12781, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12671, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12713, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12799, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12799, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12689, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12791, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12799, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12809, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12823, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12829, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12829, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12829, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12647, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12841, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12841, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12791, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12853, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12853, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12791, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12823, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12809, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12853, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12791, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12823, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12821, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12853, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12743, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12889, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12743, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12899, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12893, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12907, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12893, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12917, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12889, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12923, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12919, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12917, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12923, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12919, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12941, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12923, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12953, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12967, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12973, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12979, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12953, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12973, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12983, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨12979, 11, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13002 : ∀ N : ℕ, 13002 ≤ N → N ≤ 13501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨12941, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13003, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13009, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13009, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13007, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13003, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13001, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13009, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13007, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13033, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13007, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13037, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13043, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13003, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13049, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13063, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13063, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13049, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13033, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13043, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13063, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13049, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13033, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13007, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13093, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13099, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13049, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13103, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13099, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13109, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13103, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13121, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13093, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13127, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13099, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13121, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13147, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13121, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13109, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13171, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13177, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13121, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13177, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13187, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13121, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13177, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13187, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13183, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13001, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13219, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13219, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13217, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13163, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13219, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13229, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13187, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13249, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13249, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13187, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13241, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13267, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13241, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13249, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13259, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13267, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13229, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13291, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13291, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13297, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13297, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13187, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13309, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13259, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13291, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13313, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13327, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13331, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13313, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13339, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13339, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13309, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13331, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13339, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13337, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13309, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13331, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13337, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13297, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13367, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13381, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13381, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13367, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13339, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13337, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13399, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13399, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13399, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13397, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13411, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13417, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13417, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13367, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13411, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13421, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13417, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13367, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13441, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13441, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13441, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13367, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13421, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13451, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13463, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13477, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13463, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13469, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13477, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13487, 7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13502 : ∀ N : ℕ, 13502 ≤ N → N ≤ 14001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13469, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13477, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13513, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13513, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13499, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13469, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13513, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13537, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13537, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13411, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13469, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13399, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13553, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13567, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13553, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13567, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13577, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13591, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13591, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13597, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13597, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13591, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13577, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13499, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13613, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13627, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13633, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13633, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13619, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13627, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13613, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13619, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13627, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13649, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13633, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13523, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13669, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13669, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13619, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13681, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13681, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13691, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13687, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13711, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13711, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13711, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13709, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13723, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13729, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13679, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13723, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13721, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13729, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13691, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13721, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13757, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13729, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13763, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13759, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13757, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13763, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13789, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13789, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13763, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13781, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13807, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13807, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13781, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13789, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13799, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13807, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13757, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13831, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13831, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13829, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13763, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13831, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13841, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13693, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13799, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13841, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13789, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13859, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13873, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13879, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13877, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13873, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13883, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13879, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13877, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13903, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13901, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13921, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13921, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13907, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13931, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13903, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13913, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13931, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13903, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13901, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13913, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13967, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13963, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13913, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13967, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13963, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13913, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14002 : ∀ N : ℕ, 14002 ≤ N → N ≤ 14501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨13999, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13999, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13999, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14011, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14011, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14009, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13967, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13967, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14011, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14033, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14029, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13967, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14033, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14051, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14011, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14057, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14071, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14071, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14057, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14081, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨13933, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14087, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14083, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14081, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14107, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14107, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14081, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14029, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14087, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14107, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14057, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14029, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14051, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14107, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14081, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14143, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14149, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14087, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14153, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14149, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14159, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14159, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14143, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14177, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14173, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14159, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14197, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14197, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14087, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14207, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14177, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14197, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14207, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14221, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14221, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14221, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14207, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14143, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14177, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14221, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14207, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14177, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14251, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14249, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14221, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14243, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14251, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14249, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14221, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14243, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14281, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14281, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14207, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14293, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14293, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14243, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14249, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14293, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14303, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14143, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14249, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14323, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14293, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14341, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14347, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14347, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14321, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14341, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14327, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14347, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14249, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14303, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14347, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14369, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14341, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14327, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14389, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14389, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14387, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14401, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14407, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14057, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14419, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14369, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14437, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14437, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14423, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14449, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14449, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14447, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14461, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14461, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14447, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14431, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14321, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14479, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14479, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14369, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14423, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14479, 11, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14502 : ∀ N : ℕ, 14502 ≤ N → N ≤ 15001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨14489, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14503, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14503, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14489, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14461, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14447, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14519, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14489, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14449, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14519, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14533, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14519, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14537, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14551, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14557, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14557, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14561, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14557, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14543, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14561, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14557, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14519, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14593, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14591, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14549, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14593, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14591, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14561, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14591, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14629, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14639, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14633, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14629, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14639, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14653, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14639, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14657, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14639, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14563, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14683, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14683, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14669, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14653, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14639, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14669, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14653, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14699, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14713, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14699, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14731, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14737, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14737, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14723, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14741, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14753, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14767, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14753, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14779, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14779, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14753, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14737, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14783, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14797, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14797, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14783, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14779, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14753, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14783, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14821, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14827, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14813, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14821, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14831, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14813, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14851, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14851, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14741, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14821, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14843, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14869, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14869, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14867, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14813, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14887, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14813, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14897, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14891, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14887, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14897, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14869, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14891, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14887, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14897, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14923, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14929, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14929, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14879, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14813, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14947, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14951, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14897, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14947, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14957, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14969, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14947, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14969, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14983, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14983, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14969, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14821, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14939, 31, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15002 : ∀ N : ℕ, 15002 ≤ N → N ≤ 15501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14983, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14969, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14929, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨14983, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15017, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15031, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15031, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15017, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15013, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14891, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15031, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15017, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14939, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15061, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15073, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14951, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15077, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15091, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15091, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15077, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15101, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15083, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15101, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15073, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15121, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15121, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15107, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15101, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15139, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15139, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15137, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15131, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15139, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15149, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15131, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15139, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15161, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15107, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15139, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15173, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15187, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15193, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15199, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15199, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15199, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15173, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15193, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15131, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15217, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15217, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15107, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15173, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15227, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15227, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15199, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15233, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15259, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15263, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15233, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15271, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15271, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15277, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15277, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15263, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15289, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15289, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15287, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15269, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15307, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15319, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15319, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15269, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15331, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15331, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15331, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15329, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15313, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15287, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15349, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15349, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15299, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15361, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15361, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15361, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15359, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15373, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15377, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15359, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15377, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15391, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15377, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15383, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15391, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15401, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15383, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15391, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15413, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15427, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15427, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15413, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15439, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15413, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15451, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15451, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15401, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15443, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15461, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15467, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15451, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15473, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15373, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15467, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15502 : ∀ N : ℕ, 15502 ≤ N → N ≤ 16001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨15497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15467, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15451, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15497, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15511, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15511, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15497, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15493, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15467, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15497, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15493, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15527, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15527, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15497, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15559, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15559, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15497, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15551, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15559, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15569, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15583, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15581, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15541, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15527, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15601, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15607, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15607, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15581, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15619, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15619, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15569, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15551, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15619, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15629, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15643, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15649, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15649, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15647, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15661, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15667, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15641, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15679, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15629, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15661, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15683, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15679, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15641, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15661, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15683, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15679, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15641, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15661, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15683, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15679, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15641, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15727, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15733, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15739, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15737, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15731, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15739, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15749, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15731, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15761, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15739, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15773, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15787, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15773, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15791, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15797, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15803, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15817, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15823, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15823, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15809, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15817, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15803, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15823, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15809, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15817, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15791, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15823, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15797, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15859, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15859, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15809, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15817, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15803, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15877, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15803, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15889, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15889, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15887, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15901, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15907, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15913, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15809, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15913, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15923, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15937, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15937, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15923, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15919, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15881, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15937, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15923, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15881, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15937, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15959, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15973, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15973, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15971, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15907, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15797, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15991, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15991, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15991, 5, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16002 : ∀ N : ℕ, 16002 ≤ N → N ≤ 16501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨15881, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16001, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15971, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16007, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16001, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15973, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16007, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15991, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16001, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15973, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16007, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16033, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16033, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16007, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15991, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15797, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16033, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15971, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16057, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16063, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16069, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16067, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16063, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16073, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16087, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16073, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16091, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16111, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16111, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16069, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16103, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16057, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16127, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16141, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16141, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16139, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16111, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16141, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16139, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16111, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16141, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16139, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16087, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16097, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16189, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16187, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16193, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16189, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16187, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16183, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16193, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16187, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16217, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16231, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16231, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16229, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16189, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16249, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16231, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16253, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16273, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16267, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16253, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16273, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16267, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16229, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16267, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16301, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16273, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16187, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16301, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16273, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16319, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16333, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16339, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16339, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16229, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16319, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16339, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16349, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16363, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16363, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16369, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16369, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16319, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16381, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16381, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16319, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16363, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16361, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16381, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16319, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16363, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16349, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16411, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16411, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16417, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16417, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16223, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16421, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16427, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16411, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16433, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16453, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16453, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16451, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16447, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16433, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16453, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16451, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16451, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16481, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16487, 7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16502 : ∀ N : ℕ, 16502 ≤ N → N ≤ 17001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16447, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16493, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16477, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16487, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16411, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16493, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16519, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16519, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16519, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16493, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16451, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16519, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16529, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16453, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16487, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16529, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16547, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16561, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16561, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16573, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16573, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16547, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16567, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16553, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16573, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16451, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16567, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16529, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16603, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16553, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16573, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16553, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16573, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16619, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16633, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16633, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16631, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16603, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16529, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16651, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16651, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16631, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16651, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16661, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16619, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16651, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16657, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16631, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16693, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16703, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16699, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16661, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16693, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16703, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16729, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16703, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16747, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16747, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16649, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16763, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16759, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16661, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16763, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16787, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16759, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16729, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16787, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16811, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16811, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16823, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16831, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16831, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16829, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16843, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16843, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16829, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16823, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16843, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16829, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16729, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16811, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16673, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16879, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16829, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16883, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16879, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16889, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16903, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16903, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16901, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16741, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16883, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16921, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16921, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16927, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16931, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16901, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16931, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16937, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16921, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16943, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16927, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16937, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16963, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16937, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16921, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16943, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16981, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16987, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16993, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17002 : ∀ N : ℕ, 17002 ≤ N → N ≤ 17501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨16993, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16979, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨16987, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16937, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17011, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17011, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16937, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17021, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16943, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17041, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17041, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17047, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17053, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17053, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17027, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17047, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17033, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17053, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16943, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17077, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17077, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17027, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17047, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17033, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17093, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17027, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17093, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17107, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17107, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17093, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17099, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17077, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17123, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17137, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17137, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17137, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17123, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17107, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17117, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17137, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17123, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17093, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17167, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17167, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17167, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17117, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17137, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17159, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17117, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17191, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17191, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17189, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17203, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17209, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17209, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17207, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17203, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17189, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17209, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17207, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17117, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17239, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17239, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17239, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17189, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17209, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17231, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17257, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17257, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17231, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17239, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17189, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17257, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17207, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17239, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17093, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17257, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17231, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17293, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17299, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17299, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17189, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17293, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17291, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17317, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17291, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17341, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17341, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17327, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17351, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17333, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17359, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17359, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17333, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17341, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17351, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17377, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17377, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17383, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17389, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17387, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17401, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17401, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17387, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17383, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17419, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17419, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17417, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17431, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17417, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17443, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17449, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17449, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17387, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17443, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17393, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17467, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17417, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17471, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17477, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17491, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17497, 2, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17502 : ∀ N : ℕ, 17502 ≤ N → N ≤ 18001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨17497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17497, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17483, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17509, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17509, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17483, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17519, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17489, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17509, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17519, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17491, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17477, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17539, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17539, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17539, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17489, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17551, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17551, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17489, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17509, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17483, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17569, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17519, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17581, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17581, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17581, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17579, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17551, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17573, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17599, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17599, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17597, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17609, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17579, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17599, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17609, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17623, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17623, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17609, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17581, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17627, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17623, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17609, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17569, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17627, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17623, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17597, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17659, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17659, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17659, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17657, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17669, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17519, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17659, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17669, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17683, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17683, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17681, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17581, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17627, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17683, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17681, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17707, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17707, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17713, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17713, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17579, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17707, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17669, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17579, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17737, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17737, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17737, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17627, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17749, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17749, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17747, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17683, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17657, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17747, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17729, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17791, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17791, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17789, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17783, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17789, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17807, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17791, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17789, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17827, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17827, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17827, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17681, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17837, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17851, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17851, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17837, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17863, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17863, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17837, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17761, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17807, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17881, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17881, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17807, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17837, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17881, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17891, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17837, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17911, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17911, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17909, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17923, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17929, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17929, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17903, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17921, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17929, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17939, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17923, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17921, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17959, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17957, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17971, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17977, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17903, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17989, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17989, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17989, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17987, 7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18002 : ∀ N : ℕ, 18002 ≤ N → N ≤ 18501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17971, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17981, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17989, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17987, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18013, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17987, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17971, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17957, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18013, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17903, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17959, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17981, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18043, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18049, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18049, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18047, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18061, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18059, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18043, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18041, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18059, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18043, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18077, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18059, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18097, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18047, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨17971, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18089, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18097, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18059, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18121, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18127, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18127, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18133, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18133, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18131, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18089, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18143, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18127, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18149, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18133, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18143, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18169, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18169, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18169, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18143, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18181, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18181, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18131, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18077, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18199, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18199, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18199, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18149, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18217, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18223, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18229, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18119, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18223, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18233, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18229, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18191, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18253, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18223, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18257, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18251, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18223, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18269, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18253, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18251, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18289, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18289, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18287, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18301, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18307, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18313, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18311, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18307, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18269, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18311, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18307, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18329, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18311, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18307, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18341, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18287, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18307, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18353, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18367, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18371, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18353, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18379, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18379, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18353, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18313, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18371, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18397, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18371, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18379, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18401, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18287, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18379, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18413, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18427, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18433, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18439, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18413, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18451, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18457, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18443, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18451, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18461, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18457, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18443, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18481, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18481, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18371, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18502 : ∀ N : ℕ, 18502 ≤ N → N ≤ 19001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨18493, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18443, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18353, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18493, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18503, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18517, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18523, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18523, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18521, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18517, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18503, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18539, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18553, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18553, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18539, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18523, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18413, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18553, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18539, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18523, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18521, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18521, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18583, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18593, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18553, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18583, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18593, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18583, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18617, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18553, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18503, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18637, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18451, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18617, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18637, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18661, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18661, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18617, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18679, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18679, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18617, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18617, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18701, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18671, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18701, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18587, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18713, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18637, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18719, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18661, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18731, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18743, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18713, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18743, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18757, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18757, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18743, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18749, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18743, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18773, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18787, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18743, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18797, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18803, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18787, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18797, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18803, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18787, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18797, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18803, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18773, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18839, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18691, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18797, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18859, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18859, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18797, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18839, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18859, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18869, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18803, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18859, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18869, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18839, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18899, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18869, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18793, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18899, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18913, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18919, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18917, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18913, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18911, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18919, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18917, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18913, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18911, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18917, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18913, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18947, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18773, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18913, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18959, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18973, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18979, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18979, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18917, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18973, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18959, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18979, 11, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19002 : ∀ N : ℕ, 19002 ≤ N → N ≤ 19501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact ⟨18917, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19001, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18947, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19009, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18959, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18979, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19013, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19009, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18959, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19031, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19013, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19031, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨18787, 131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19037, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19051, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19051, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19037, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19009, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19031, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19069, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18959, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19081, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19081, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19073, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19081, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19079, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19073, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19081, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19079, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19037, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19121, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18911, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19121, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19081, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19079, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19141, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19141, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19139, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19051, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19121, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19157, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19139, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19157, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19141, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19163, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19087, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19157, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19183, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19181, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19141, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19163, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19181, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19207, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19207, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19213, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19213, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19219, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19219, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19157, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19231, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19237, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19237, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19211, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19249, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19249, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19139, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19181, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19273, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19259, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19157, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19259, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19289, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19163, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19309, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19309, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19259, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19301, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19309, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19319, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19333, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19333, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19319, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19289, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19333, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19319, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19301, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19333, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19211, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19267, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19301, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19319, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19381, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19387, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19387, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19373, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19381, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19391, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19403, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19373, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19381, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19403, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19417, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19417, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19423, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19429, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19427, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19441, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19441, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19447, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19433, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19427, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19471, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19483, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19489, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19489, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19463, 19, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19502 : ∀ N : ℕ, 19502 ≤ N → N ≤ 20000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19501, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19507, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19507, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19507, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19457, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19501, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19463, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19507, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19469, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19531, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19531, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19469, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19543, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19543, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19541, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19427, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19553, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19489, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19559, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19553, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19571, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19577, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19501, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19597, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19603, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19609, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19609, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19609, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19603, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19553, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19609, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19571, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19603, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19577, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19609, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19603, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19577, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19609, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19603, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19577, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19531, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19661, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19597, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19559, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19681, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19681, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19687, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19661, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19697, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19717, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19717, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19583, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19709, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19717, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19727, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19709, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19717, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19739, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19753, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19709, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19753, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19777, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19777, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19777, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19759, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19709, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19801, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19801, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19801, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19751, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19813, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19819, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19819, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19819, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19793, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19813, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19819, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19709, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19843, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19843, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19841, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19739, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19861, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19867, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19867, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19853, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19861, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19867, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19853, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19891, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19891, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19889, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19861, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19891, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19889, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19763, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19913, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19927, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19927, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19927, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19913, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19919, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19927, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19937, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19949, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19919, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19927, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19949, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19963, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19961, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19919, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19973, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19813, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19979, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨19993, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a185091_R2_H1_R1_H1

open OMA.Sol_oeis_a185091_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H1 := by
  intro N h1 h2 x0 x1
  by_cases c10002 : N ≤ 10501
  · exact C10002 N (by omega) c10002 x0 x1
  by_cases c10502 : N ≤ 11001
  · exact C10502 N (by omega) c10502 x0 x1
  by_cases c11002 : N ≤ 11501
  · exact C11002 N (by omega) c11002 x0 x1
  by_cases c11502 : N ≤ 12001
  · exact C11502 N (by omega) c11502 x0 x1
  by_cases c12002 : N ≤ 12501
  · exact C12002 N (by omega) c12002 x0 x1
  by_cases c12502 : N ≤ 13001
  · exact C12502 N (by omega) c12502 x0 x1
  by_cases c13002 : N ≤ 13501
  · exact C13002 N (by omega) c13002 x0 x1
  by_cases c13502 : N ≤ 14001
  · exact C13502 N (by omega) c13502 x0 x1
  by_cases c14002 : N ≤ 14501
  · exact C14002 N (by omega) c14002 x0 x1
  by_cases c14502 : N ≤ 15001
  · exact C14502 N (by omega) c14502 x0 x1
  by_cases c15002 : N ≤ 15501
  · exact C15002 N (by omega) c15002 x0 x1
  by_cases c15502 : N ≤ 16001
  · exact C15502 N (by omega) c15502 x0 x1
  by_cases c16002 : N ≤ 16501
  · exact C16002 N (by omega) c16002 x0 x1
  by_cases c16502 : N ≤ 17001
  · exact C16502 N (by omega) c16502 x0 x1
  by_cases c17002 : N ≤ 17501
  · exact C17002 N (by omega) c17002 x0 x1
  by_cases c17502 : N ≤ 18001
  · exact C17502 N (by omega) c17502 x0 x1
  by_cases c18002 : N ≤ 18501
  · exact C18002 N (by omega) c18002 x0 x1
  by_cases c18502 : N ≤ 19001
  · exact C18502 N (by omega) c18502 x0 x1
  by_cases c19002 : N ≤ 19501
  · exact C19002 N (by omega) c19002 x0 x1
  exact C19502 N (by omega) h2 x0 x1
