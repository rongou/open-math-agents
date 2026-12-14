import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a185091_R2_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ N : ℕ, 30001 ≤ N → N ≤ 30500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨29927, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29983, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29989, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29927, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30013, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30011, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29983, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29873, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30011, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29983, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30029, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30013, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30011, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30029, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30013, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30047, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30029, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30013, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30059, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30071, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29921, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29989, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30071, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨29983, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30029, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30091, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30103, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30109, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30059, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30113, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30109, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30119, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30133, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30139, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30139, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30137, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30133, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30119, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30139, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30137, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30047, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30169, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30169, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30169, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30119, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30181, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30187, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30187, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30161, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30119, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30197, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30197, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30223, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30223, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30197, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30181, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30203, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30119, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30253, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30259, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30259, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30197, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30271, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30271, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30271, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30269, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30253, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30203, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30271, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30269, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30047, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30271, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30293, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30307, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30319, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30293, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30313, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30323, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30319, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30269, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30323, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30347, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30341, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30313, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30347, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30319, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30341, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30367, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30367, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30341, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30241, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30347, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30367, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30269, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30391, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30389, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30403, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30403, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30403, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30389, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30313, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30347, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30403, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30389, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30293, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30241, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30431, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30389, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30431, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30449, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30253, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30431, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30469, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30469, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30467, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30449, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30469, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30467, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ N : ℕ, 30501 ≤ N → N ≤ 31000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30491, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30497, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30491, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30517, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30517, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30491, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30529, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30529, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30467, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30539, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30509, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30529, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30553, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30553, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30559, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30559, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30557, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30553, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30577, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30577, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30467, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30559, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30557, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30559, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30593, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30577, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30559, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30593, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30577, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30427, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30593, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30631, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30643, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30649, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30649, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30661, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30661, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30661, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30539, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30593, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30671, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30643, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30677, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30689, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30671, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30703, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30707, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30689, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30707, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30703, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30713, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30727, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30727, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30697, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30707, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30727, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30713, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30697, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30671, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30757, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30763, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30763, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30713, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30707, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30781, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30781, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30707, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30763, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30773, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30781, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30671, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30773, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30803, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30817, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30817, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30803, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30829, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30829, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30829, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30803, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30841, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30841, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30839, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30853, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30859, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30859, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30809, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30871, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30871, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30869, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30881, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30851, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30871, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30881, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30839, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30871, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30893, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30853, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30851, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30893, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30841, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30911, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30871, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30893, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30931, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30931, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30937, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30911, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30949, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30839, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30931, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30941, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30911, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30941, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30971, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30983, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ N : ℕ, 31001 ≤ N → N ≤ 31500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨30859, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30983, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30931, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30983, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31013, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30949, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31019, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31033, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31039, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31013, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31051, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31051, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31063, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31069, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31069, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31019, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31081, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31081, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31081, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31079, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31013, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31081, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31091, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31063, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31081, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31091, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31063, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30977, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31123, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31123, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31121, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31081, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31079, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31121, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31147, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31153, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31159, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31013, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31153, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31151, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31177, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31189, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31193, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31139, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31193, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31189, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31151, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31183, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31193, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31219, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31193, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31231, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31237, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31237, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31223, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31249, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31249, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31247, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31259, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31253, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31271, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31253, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31271, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31267, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31277, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31249, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31271, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31267, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31277, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31249, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31271, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31277, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31237, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31321, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31327, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31333, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31319, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31327, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31333, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31319, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31357, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31357, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31307, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31327, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31337, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31357, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31319, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31253, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31387, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31393, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31397, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31393, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31397, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31393, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31397, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31393, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31379, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31253, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31393, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31231, 113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31397, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31357, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31397, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31477, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31477, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31481, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31271, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31489, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31489, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ N : ℕ, 31501 ≤ N → N ≤ 32000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨31379, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31481, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31489, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31391, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31513, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31511, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31387, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31517, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31531, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31531, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31531, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31517, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31543, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31541, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31513, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31547, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31543, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31541, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31573, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31573, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31547, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31517, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31573, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31583, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31567, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31541, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31583, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31601, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31573, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31567, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31601, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31627, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31627, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31627, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31601, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31477, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31607, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31517, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31643, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31663, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31649, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31657, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31663, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31649, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31687, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31541, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31649, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31657, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31643, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31699, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31649, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31723, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31729, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31727, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31741, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31727, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31721, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31751, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31723, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31649, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31771, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31771, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31769, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31751, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31771, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31769, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31727, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31793, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31729, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31799, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31771, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31793, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31817, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31799, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31771, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31799, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31723, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31741, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31727, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31849, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31849, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31849, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31847, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31859, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31793, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31849, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31859, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31859, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31891, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31891, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31883, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31793, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31891, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31793, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31907, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31891, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31849, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31907, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31891, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31873, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31883, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31957, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31963, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31817, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31907, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31981, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31981, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31907, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31991, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31973, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ N : ℕ, 32001 ≤ N → N ≤ 32500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31981, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31991, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31973, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32009, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32003, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31963, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32009, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31981, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32003, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32029, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32029, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨31963, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32009, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32029, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32027, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32051, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31973, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32059, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32063, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32057, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32063, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32077, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32077, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32089, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32089, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32063, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32069, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32089, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32099, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32083, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32057, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32119, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32119, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32089, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32099, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32119, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32117, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32143, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32143, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32143, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32141, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32077, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32099, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32141, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32089, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32159, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32173, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32173, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32173, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32159, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32117, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32191, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32191, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32189, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32203, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32203, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32189, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32213, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32183, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32203, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32213, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32173, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32159, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32233, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32237, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32183, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32203, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32237, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32257, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32183, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32251, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32261, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32257, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32159, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32251, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32261, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32257, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32159, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32251, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32261, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32299, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32297, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32303, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32299, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32309, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32323, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32321, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32257, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32341, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32341, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32341, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32327, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32353, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32359, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32363, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32309, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32371, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32371, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32377, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32377, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32363, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32371, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32381, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32377, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32363, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32401, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32401, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32327, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32413, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32413, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32411, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32369, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32423, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32359, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32429, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32443, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32443, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32441, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32413, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32423, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32443, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32441, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32467, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32467, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32467, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32441, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32479, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32479, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32429, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32491, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ N : ℕ, 32501 ≤ N → N ≤ 33000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨32497, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32503, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32507, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32441, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32497, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32507, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32503, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32441, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32497, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32507, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32533, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32531, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32503, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32537, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32533, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32531, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32503, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32537, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32563, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32569, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32507, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32573, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32587, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32587, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32573, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32569, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32579, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32573, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32611, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32611, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32609, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32621, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32611, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32621, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32611, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32633, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32647, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32653, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32653, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32647, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32633, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32653, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32647, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32621, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32653, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32633, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32687, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32647, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32693, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32707, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32707, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32713, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32719, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32719, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32717, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32713, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32603, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32719, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32717, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32713, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32687, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32749, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32749, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32687, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32719, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32693, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32749, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32687, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32717, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32779, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32779, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32717, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32789, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32783, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32797, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32803, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32803, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32801, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32797, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32783, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32803, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32801, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32797, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32771, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32789, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32833, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32843, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32839, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32801, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32833, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32843, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32869, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32869, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32843, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32839, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32801, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32887, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32887, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32693, 103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32869, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32843, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32887, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32789, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32911, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32917, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32917, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32917, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32843, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32911, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32909, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32783, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32941, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32941, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32939, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32911, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32933, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32939, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32911, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32957, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32971, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32971, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32969, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32983, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32969, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ N : ℕ, 33001 ≤ N → N ≤ 33500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨32987, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32999, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32993, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32917, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32999, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33013, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32999, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32993, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33029, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33023, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33037, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33037, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33023, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33049, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33023, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨32983, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33053, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33049, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32999, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33073, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33073, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33071, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33053, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33091, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33091, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33091, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33029, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33073, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33083, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33053, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33113, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33073, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33119, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33091, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33113, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33049, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33119, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33091, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33113, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33151, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33151, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33149, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33107, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33151, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33073, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33119, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33179, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33199, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33199, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33203, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33149, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33211, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33211, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33211, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33223, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33223, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33203, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33223, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33247, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33247, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33247, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33113, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33203, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33247, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33149, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33203, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33247, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33181, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33203, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33289, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33289, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33289, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33287, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33301, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33301, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33287, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33161, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33311, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33247, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33317, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33331, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33331, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33331, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33329, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33343, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33349, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33349, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33347, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33353, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33349, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33359, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33343, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33353, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33377, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33359, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33343, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33377, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33391, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33391, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33391, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33377, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33403, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33403, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33409, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33413, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33359, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33403, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33413, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33427, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33427, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33427, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33413, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33409, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33359, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33427, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33413, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33409, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33311, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33457, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33347, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33469, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33469, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33359, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33461, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33487, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ N : ℕ, 33501 ≤ N → N ≤ 34000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33493, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33479, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33377, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33493, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33503, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33487, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33461, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33521, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33503, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33529, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33503, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33487, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33533, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33547, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33547, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33547, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33533, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33529, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33503, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33533, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33563, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33577, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33577, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33581, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33563, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33589, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33589, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33589, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33587, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33601, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33601, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33601, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33599, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33613, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33619, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33623, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33617, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33623, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33641, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33623, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33647, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33641, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33637, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33647, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33619, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33641, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33637, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33647, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33619, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33641, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33679, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33679, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33629, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33637, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33623, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33679, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33641, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33703, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33703, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33641, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33647, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33721, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33721, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33647, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33703, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33739, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33713, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33751, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33751, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33757, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33757, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33757, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33647, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33769, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33769, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33773, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33751, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33773, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33769, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33767, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33773, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33791, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33751, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33797, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33811, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33811, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33811, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33809, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33769, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33791, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33829, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33829, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33829, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33827, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33811, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33809, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33829, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33827, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33797, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33851, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33857, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33871, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33871, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33857, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33829, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33863, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33889, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33893, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33863, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33871, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33893, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33889, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33851, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33893, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33889, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33911, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33893, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33931, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33931, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33937, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33941, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33923, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33931, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33941, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33937, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33923, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33961, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33961, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33967, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33967, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33941, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33961, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33923, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33967, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33857, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33961, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33923, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ N : ℕ, 34001 ≤ N → N ≤ 34500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨33997, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33997, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33923, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33967, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33941, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33997, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33863, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33941, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33997, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34019, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34033, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34033, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33893, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34033, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34031, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34057, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34031, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34061, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34057, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34019, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34061, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34057, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34031, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34061, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34057, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34031, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨33967, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33893, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34057, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34031, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34039, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34061, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34123, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34129, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34129, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34129, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34127, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34141, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34147, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34147, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34147, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨33941, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34159, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34157, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34171, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34171, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34157, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34183, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34183, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34157, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34141, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34127, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34183, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34061, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34129, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34127, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34213, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34213, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34211, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34183, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34217, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34231, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34231, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34217, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34213, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34211, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34231, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34217, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34127, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34261, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34267, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34273, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34259, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34283, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34253, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34273, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34283, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34297, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34297, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34303, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34303, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34301, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34283, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34313, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34327, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34327, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34313, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34337, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34319, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34327, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34351, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34351, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34351, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34337, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34361, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34283, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34369, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34369, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34367, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34381, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34381, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34367, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34351, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34361, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34381, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34367, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34403, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34337, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34381, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34403, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34327, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34361, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34421, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34403, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34429, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34429, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34429, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34403, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34421, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34429, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34439, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34351, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34421, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34439, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34351, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34457, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34471, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34471, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34471, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34469, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34483, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34487, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34469, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34381, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ N : ℕ, 34501 ≤ N → N ≤ 35000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨34487, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34501, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34501, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34499, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34513, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34513, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34519, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34519, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34519, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34469, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34513, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34511, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34537, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34543, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34499, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34543, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34421, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34511, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34543, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34457, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34511, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34469, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34591, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34591, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34591, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34589, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34603, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34589, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34613, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34603, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34613, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34607, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34613, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34631, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34603, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34613, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34651, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34651, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34651, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34649, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34549, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34631, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34649, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34673, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34667, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34673, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34687, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34687, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34693, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34679, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34673, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34693, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34703, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34687, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34649, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34703, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34729, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34729, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34703, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34721, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34747, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34747, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34721, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34759, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34763, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34757, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34729, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34763, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34759, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34757, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34763, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34759, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34781, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34693, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34763, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34759, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34781, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34807, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34807, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34807, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34781, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34819, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34819, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34819, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34757, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34729, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34763, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34819, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34781, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34843, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34843, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34849, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34849, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34849, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34847, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34843, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34841, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34849, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34847, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34841, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34871, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34877, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34849, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34883, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34897, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34897, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34897, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34883, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34819, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34877, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34883, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34913, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34897, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34919, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34843, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34913, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34939, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34939, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34939, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34913, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34949, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34919, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34939, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34949, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34963, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34961, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34897, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34919, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34981, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34981, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34981, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34919, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34963, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34961, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ N : ℕ, 35001 ≤ N → N ≤ 35500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34981, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34919, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34963, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34949, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34981, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34883, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34963, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34961, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35023, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35027, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34961, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34981, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35027, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35023, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34961, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨34849, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35027, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35053, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35059, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35059, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35059, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨34949, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35051, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35059, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35069, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35089, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35089, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35027, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35099, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35081, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35111, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35081, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35111, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35117, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35129, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35111, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35129, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35141, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35111, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35149, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35099, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35149, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35159, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35149, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35171, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35149, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35171, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35141, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35171, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35107, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35201, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35053, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35159, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35221, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35221, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35227, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35227, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35227, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35201, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35221, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35171, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35227, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35129, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35251, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35257, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35257, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35257, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35111, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35267, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35201, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35257, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35267, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35281, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35281, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35279, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35291, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35281, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35291, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35251, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35311, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35311, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35317, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35323, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35327, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35201, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35317, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35201, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35317, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35339, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35353, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35353, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35339, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35363, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35153, 109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35353, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35363, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35323, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35129, 127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35381, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35363, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35311, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35381, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35363, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35401, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35401, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35407, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35407, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35407, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35419, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35393, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35401, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35423, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35437, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35437, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35437, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35423, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35449, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35449, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35447, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35461, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35461, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35447, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35419, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35393, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35461, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35447, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35407, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35129, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35491, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35491, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ N : ℕ, 35501 ≤ N → N ≤ 36000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨35491, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35381, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35461, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35447, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35509, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35509, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35509, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35507, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35521, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35521, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35527, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35533, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35533, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35531, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35537, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35533, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35543, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35537, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35533, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35543, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35569, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35543, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35573, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35569, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35531, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35597, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35591, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35593, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35617, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35617, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35617, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35617, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35573, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35617, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35591, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35491, 83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35617, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35527, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35671, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35671, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35573, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35543, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35671, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35573, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35591, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35671, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35671, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35597, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35731, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35731, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35731, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35729, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35569, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35603, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35729, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35753, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35759, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35753, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35759, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35771, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35753, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35771, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35731, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35753, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35677, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35771, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35797, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35797, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35803, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35809, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35809, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35759, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35803, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35801, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35809, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35771, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35801, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35837, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35851, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35851, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35837, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35863, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35869, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35869, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35759, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35801, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35869, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35879, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35863, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35837, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35899, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35899, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35899, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35897, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35911, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35911, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35911, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35897, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35923, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35923, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35897, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35879, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35923, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35933, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35869, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35879, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35951, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35933, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35869, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35951, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35933, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35969, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35963, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35977, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35983, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35983, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35969, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ N : ℕ, 36001 ≤ N → N ≤ 36500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨35963, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35999, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35993, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36007, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36007, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36013, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36017, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36011, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36007, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36017, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36013, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36011, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36037, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36037, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36037, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36011, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36007, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36017, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36037, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35999, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36061, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36067, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36067, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36073, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36073, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36073, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36011, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36017, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36073, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36083, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36097, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36083, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36109, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36109, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36109, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36067, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35993, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36109, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36107, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36131, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36017, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36137, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36131, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36067, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36137, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36151, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36151, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36151, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36137, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36161, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36131, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36151, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36161, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36097, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36107, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36151, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36161, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36187, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36187, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36161, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36109, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36191, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36187, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36137, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36191, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36217, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36217, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36191, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36229, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36229, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36107, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36191, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36137, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36241, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36263, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36209, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36269, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36263, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36277, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36277, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36263, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36187, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36269, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36263, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36293, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36307, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36307, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36319, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36319, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36319, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36293, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36313, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36299, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36319, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36269, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36341, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36353, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36299, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36353, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36313, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36299, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36373, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36373, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36299, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36353, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36389, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36383, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36389, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36373, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36383, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36319, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36389, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36373, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36383, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36389, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36373, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36299, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36433, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36433, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36433, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36383, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36389, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36451, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36457, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36457, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36457, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36383, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36469, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36469, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36473, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36467, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36479, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36473, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36469, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36479, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36493, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ N : ℕ, 36501 ≤ N → N ≤ 37000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36497, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36479, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36451, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36493, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36479, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36343, 89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36523, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36523, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36529, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36529, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36527, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36527, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36559, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36559, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36571, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36571, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36571, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36583, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36583, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36587, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36473, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36541, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36587, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36599, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36473, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36607, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36607, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36541, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36599, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36607, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36497, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36599, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36637, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36637, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36643, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36643, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36629, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36599, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36643, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36653, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36637, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36599, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36653, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36671, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36683, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36677, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36691, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36691, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36697, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36697, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36697, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36683, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36709, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36683, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36721, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36721, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36721, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36671, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36691, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36713, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36739, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36739, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36739, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36713, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36683, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36739, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36749, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36683, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36761, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36721, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36767, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36781, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36781, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36787, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36787, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36793, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36793, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36793, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36791, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36787, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36749, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36809, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36791, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36787, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36809, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36791, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36787, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36821, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36779, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36787, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36833, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36847, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36847, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36833, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36791, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36847, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36857, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36871, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36877, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36877, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36767, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36857, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36877, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36887, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36901, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36901, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36899, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36913, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36913, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36919, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36919, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36857, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36931, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36931, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36931, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36929, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36943, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36943, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36947, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36929, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36913, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36947, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36943, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36929, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36913, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36947, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36973, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36973, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36979, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36979, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36929, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36973, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36923, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ N : ℕ, 37001 ≤ N → N ≤ 37500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨36997, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37003, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37003, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37003, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36929, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37013, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36947, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37021, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37021, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37021, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37019, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37003, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37013, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37039, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37039, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37013, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37049, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37019, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37057, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37057, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37061, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36947, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37039, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37061, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37057, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37019, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37039, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37061, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37087, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37087, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37087, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37061, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37019, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37087, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37097, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37057, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36923, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37117, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37117, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37123, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37123, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37123, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37097, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37117, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37019, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37061, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37117, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37139, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37123, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37097, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37159, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37159, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37159, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37097, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37171, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37171, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37171, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37097, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36887, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37189, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37189, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37139, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37201, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37201, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37199, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37171, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37181, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37199, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37223, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37217, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37201, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37159, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37217, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37243, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37217, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37253, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37253, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37189, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37199, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37273, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37277, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37277, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37273, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37277, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37273, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37309, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37309, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37307, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37321, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37321, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37307, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37243, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37313, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37339, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37339, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37339, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37337, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37321, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37223, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37357, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37357, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37363, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37363, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37369, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37369, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37369, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37307, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37379, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37361, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37369, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37379, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37363, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37361, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37379, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37363, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37397, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37379, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37363, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37409, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37423, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37423, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37423, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37409, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37357, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37379, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37441, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37441, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37447, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37447, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37447, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37397, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37441, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37379, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37463, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37409, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37441, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37463, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37447, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37409, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37483, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37483, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37489, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37489, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37493, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ N : ℕ, 37501 ≤ N → N ≤ 38000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨37463, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37501, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37507, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37507, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37493, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37517, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37511, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37507, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37517, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37529, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37511, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37537, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37537, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37537, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37511, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37549, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37549, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37549, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37547, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37561, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37561, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37567, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37567, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37573, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37573, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37579, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37579, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37579, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37529, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37591, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37591, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37591, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37589, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37573, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37571, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37589, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37573, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37607, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37589, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37573, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37619, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37633, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37633, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37633, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37619, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37643, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37589, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37649, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37643, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37657, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37657, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37663, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37663, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37663, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37657, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37643, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37663, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37657, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37619, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37693, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37699, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37699, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37693, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37691, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37717, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37691, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37699, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37619, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37699, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37589, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37747, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37747, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37747, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37397, 181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37691, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37747, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37691, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37747, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37649, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37783, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37783, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37781, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37643, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37781, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37717, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37799, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37813, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37813, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37813, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37811, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37783, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37529, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37831, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37831, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37831, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37781, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37813, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37811, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37781, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37853, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37847, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37861, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37861, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37847, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37871, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37853, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37879, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37879, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37879, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37853, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37889, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37871, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37897, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37897, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37897, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37871, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37907, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37889, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37897, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37907, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37879, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37889, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37897, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37907, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37879, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37853, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37897, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37907, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37831, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37889, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37951, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37951, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37957, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37957, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37963, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37963, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37967, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37889, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37957, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37967, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37963, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37853, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37987, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37987, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37993, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ N : ℕ, 38001 ≤ N → N ≤ 38500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37997, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37991, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37987, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37997, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38011, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38011, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38011, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37997, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37993, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37991, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38011, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37997, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨37993, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37967, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38039, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37889, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38047, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38053, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38053, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38053, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38047, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37997, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38069, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38047, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38069, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38083, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38083, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38083, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38069, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38053, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38083, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38069, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38053, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38113, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38119, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38119, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38069, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38113, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37991, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38119, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38069, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38113, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37991, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38149, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38149, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38153, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38119, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38153, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38167, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38167, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38167, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38153, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38177, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38039, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38183, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38177, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38189, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38183, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38197, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38197, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38201, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38183, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38167, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38201, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38197, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38183, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38219, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38201, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38197, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38219, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38231, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38201, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38239, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38239, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38239, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38237, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38197, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38231, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38239, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38237, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38261, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38231, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38239, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38261, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38273, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38219, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38281, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38281, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38287, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38287, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38287, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38273, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38299, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38299, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38303, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38273, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38281, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38303, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38317, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38321, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38303, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38329, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38329, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38333, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38327, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38299, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38333, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38329, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38327, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38351, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38333, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38329, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38351, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38287, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38333, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38371, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38377, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38377, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38377, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38351, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38333, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38393, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38327, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38393, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38377, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38351, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38393, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38377, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38351, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38393, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38431, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38321, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38329, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38327, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38449, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38449, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38453, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38447, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38453, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38453, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ N : ℕ, 38501 ≤ N → N ≤ 39000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨38299, 101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38201, 151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38501, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38447, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38501, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38501, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38449, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38431, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38501, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38459, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38543, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38393, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38461, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38543, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38557, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38557, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38561, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38543, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38569, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38569, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38567, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38371, 107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38561, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38569, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38567, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38593, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38593, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38593, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38567, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38603, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38453, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38611, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38611, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38611, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38609, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38593, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38603, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38629, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38629, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38629, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38603, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38639, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38609, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38629, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38639, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38653, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38653, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38653, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38651, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38611, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38609, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38671, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38677, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38677, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38677, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38651, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38671, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38669, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38693, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38639, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38699, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38693, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38707, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38707, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38713, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38713, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38713, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38711, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38723, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38693, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38729, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38723, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38737, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38737, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38737, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38723, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38749, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38749, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38747, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38707, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38767, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38767, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38767, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38693, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38749, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38747, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38783, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38791, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38791, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38803, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38803, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38803, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38737, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38783, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38821, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38821, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38747, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38833, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38833, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38839, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38839, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38839, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38851, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38851, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38851, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38729, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38861, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38783, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38867, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38861, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38873, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38867, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38851, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38873, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38833, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38867, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38891, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38873, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38821, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38891, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38903, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38873, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38833, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38903, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38917, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38917, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38923, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38923, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38923, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38921, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38933, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38903, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38923, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38933, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38917, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38891, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38953, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38959, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38959, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38959, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38933, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38971, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38977, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38903, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38971, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38933, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38993, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ N : ℕ, 39001 ≤ N → N ≤ 39500 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact ⟨38867, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38971, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38993, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38891, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38971, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38993, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39019, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39019, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39023, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38993, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39023, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39019, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38921, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39043, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39043, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39047, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39041, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39047, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39043, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39041, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨38977, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39047, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39043, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39041, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39079, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39079, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39079, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨38933, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39089, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39023, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39097, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39097, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39103, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39103, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39107, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39089, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39113, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39107, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39119, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39113, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39097, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39119, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39133, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39133, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39139, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39139, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39139, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39113, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39133, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39119, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39157, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39157, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39163, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39163, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39163, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39161, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39157, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39119, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39181, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39181, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39181, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39119, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39191, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39161, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39199, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39199, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39199, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39089, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39209, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39191, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39217, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39217, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39217, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39191, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39229, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39229, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39233, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39227, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39241, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39241, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39241, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39239, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39251, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39233, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39241, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39251, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39163, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39233, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39241, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39251, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39199, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39209, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39241, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39251, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39199, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39233, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39293, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39239, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39301, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39301, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39301, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39251, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39313, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39313, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39317, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39251, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39323, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39313, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39323, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39199, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39343, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39343, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39343, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39341, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39313, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39323, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39359, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39341, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39367, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39367, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39373, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39373, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39373, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39371, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39383, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39373, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39383, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39397, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39397, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39397, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39383, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39409, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39409, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39409, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39383, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39419, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39341, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39409, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39419, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39343, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39439, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39439, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39443, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39451, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39451, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39451, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39341, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39461, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39443, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39451, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39461, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39397, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39443, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39451, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39461, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39409, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39419, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39451, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39461, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ N : ℕ, 39501 ≤ N → N ≤ 40000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39499, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39499, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39503, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39317, 97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39511, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39511, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39511, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39509, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39521, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39503, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39511, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39521, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39397, 71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39503, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39541, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39419, 67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39551, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39521, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39551, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39563, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39509, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39569, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39563, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39499, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39569, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39581, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39563, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39511, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39563, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39511, 47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39607, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39607, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39607, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39619, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39619, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39623, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39569, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39631, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39631, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39631, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39623, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39631, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39541, 59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39623, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39659, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39667, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39667, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39671, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39521, 79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39679, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39679, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39679, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39569, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39397, 149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39671, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39679, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39703, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39703, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39709, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39709, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39709, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39659, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39719, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39581, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39727, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39727, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39733, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39733, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39733, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39719, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39727, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39293, 229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39749, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39719, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39727, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39749, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39761, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39623, 73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39769, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39769, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39769, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39719, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39779, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39761, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39769, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39779, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39791, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39761, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39799, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39799, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39799, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39749, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39769, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39791, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39799, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39761, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39821, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39791, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39829, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39829, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39829, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39827, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39841, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39841, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39847, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39847, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39847, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39821, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39857, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39839, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39863, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39857, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39869, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39863, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39877, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39877, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39883, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39883, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39887, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39869, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39877, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39901, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39901, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39901, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39883, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39857, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39901, 11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39883, 23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39869, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39929, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39863, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39937, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39937, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39937, 5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39847, 53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39929, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39953, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39883, 41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39953, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39937, 17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39887, 43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39971, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39953, 13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39979, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39979, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39983, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39953, 19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨39989, 3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39983, 7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x1 (by decide)
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a185091_R2_H1_R1_H3

open OMA.Sol_oeis_a185091_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H3 := by
  intro N h1 h2 x0 x1
  by_cases c30001 : N ≤ 30500
  · exact C30001 N (by omega) c30001 x0 x1
  by_cases c30501 : N ≤ 31000
  · exact C30501 N (by omega) c30501 x0 x1
  by_cases c31001 : N ≤ 31500
  · exact C31001 N (by omega) c31001 x0 x1
  by_cases c31501 : N ≤ 32000
  · exact C31501 N (by omega) c31501 x0 x1
  by_cases c32001 : N ≤ 32500
  · exact C32001 N (by omega) c32001 x0 x1
  by_cases c32501 : N ≤ 33000
  · exact C32501 N (by omega) c32501 x0 x1
  by_cases c33001 : N ≤ 33500
  · exact C33001 N (by omega) c33001 x0 x1
  by_cases c33501 : N ≤ 34000
  · exact C33501 N (by omega) c33501 x0 x1
  by_cases c34001 : N ≤ 34500
  · exact C34001 N (by omega) c34001 x0 x1
  by_cases c34501 : N ≤ 35000
  · exact C34501 N (by omega) c34501 x0 x1
  by_cases c35001 : N ≤ 35500
  · exact C35001 N (by omega) c35001 x0 x1
  by_cases c35501 : N ≤ 36000
  · exact C35501 N (by omega) c35501 x0 x1
  by_cases c36001 : N ≤ 36500
  · exact C36001 N (by omega) c36001 x0 x1
  by_cases c36501 : N ≤ 37000
  · exact C36501 N (by omega) c36501 x0 x1
  by_cases c37001 : N ≤ 37500
  · exact C37001 N (by omega) c37001 x0 x1
  by_cases c37501 : N ≤ 38000
  · exact C37501 N (by omega) c37501 x0 x1
  by_cases c38001 : N ≤ 38500
  · exact C38001 N (by omega) c38001 x0 x1
  by_cases c38501 : N ≤ 39000
  · exact C38501 N (by omega) c38501 x0 x1
  by_cases c39001 : N ≤ 39500
  · exact C39001 N (by omega) c39001 x0 x1
  exact C39501 N (by omega) h2 x0 x1
