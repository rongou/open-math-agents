import OMAReductions.R_oeis_a399669_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a399669_R2_H1_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨83, 9923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 9967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 10091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨37, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 10357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 10343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 10399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 10429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 10501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 10531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 10463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 10487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 10639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 10663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 10711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 10753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 10739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 10781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨37, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 10799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 10891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 10889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 10909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 10889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 10909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 10973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 10979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 10987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 10979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨11, 10993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 10979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 10987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨59, 10993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 11087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 11131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 11173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 11197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 11213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 11177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 11279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 11423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 11443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 11551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 11483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 11593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨61, 11621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 11699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 11743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 11717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 11731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 11813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 11839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 11863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 11831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 11909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 11909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 11941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 11953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 11969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 11969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨17, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 11981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 11987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 12007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 12011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 12073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, 11969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 12113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 12163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 12161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 12329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 12343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 12347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 12413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 12437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 12569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 12619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 12539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 12721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 12689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 12763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 12743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 12841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 12853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 12821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 12853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 12841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 12853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 12809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 12917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 12923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 12959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 12973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 12959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 12983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 12983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 12983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 13009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 13063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨61, 13037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 13183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 13187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 13267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 13297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 13259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 13339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 13399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 13417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 13397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 13499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 13633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 13723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 13709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 13859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 13913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 13933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨37, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 13963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 13967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨7, 13997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 13997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 14011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 14083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 14107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 14083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 14107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 14087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 14173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 14159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 14251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨37, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 14281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 14249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 14389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 14449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 14461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 14423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 14563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 14593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 14543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 14867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 14891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 14923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 14939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨47, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 14983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨61, 14957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 15031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 15467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 15473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 15581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 15679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 15683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨53, 15679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 15823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 15823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 15817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 15823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 15809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 15803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 15803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 15889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 15913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 15887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 15937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 15923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 15971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 15971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 15971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 15973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 15973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 15971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨47, 15959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 16001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 16033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 16073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 16103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨47, 16141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 16231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 16229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 16253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 16301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 16369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨47, 16369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 16319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 16453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 16487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 16567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 16553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 16729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 16703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 16747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 16661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 16759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 16831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 16843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 16843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 16871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 16903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 16937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 16979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 16987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 16979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨11, 16993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 16979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 16993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 16979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 16979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 17053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 17027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 17257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 17239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, 17189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨47, 17497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 17609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 17623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 17683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 17729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨41, 17791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 17789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 17863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 17837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 17939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 17939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 17959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 17971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 17957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨17, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 17989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 17987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 18013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨31, 18143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 18149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 18191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 18379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 18353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 18413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 18401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 18457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 18503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 18521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 18553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨47, 18541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 18539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 18587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨59, 18583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 18593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 18679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 18617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 18749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 18797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨61, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 18797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 18917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 18917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 18919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 18947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 18973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 18947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 18979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 18979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨47, 18959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨23, 19051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 19087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 19081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 19121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 19219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 19163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 19237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 19211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 19211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 19301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 19309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 19319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 19403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 19489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨29, 19507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 19469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 19603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 19577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 19577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 19609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 19661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨83, 19603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, 19583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨19, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨17, 19801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 19739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 19793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨11, 19861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 19841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨13, 19919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 19919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 19961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by norm_num)
  · exact ⟨7, 19991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 19991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_oeis_a399669_R2_H1_R1_H2

open OMA.Sol_oeis_a399669_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a399669_R2_H1_R1.H2 := by
  intro n h1 h2 x0 x1
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0 x1
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0 x1
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0 x1
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0 x1
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0 x1
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 x0 x1
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0 x1
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0 x1
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0 x1
  exact C9501 n (by omega) h2 x0 x1
