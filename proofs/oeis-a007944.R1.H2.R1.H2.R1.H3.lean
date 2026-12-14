import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ n : ℕ, 30001 ≤ n → n ≤ 30500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨13, 29989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 29921, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 29989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 29989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 29927, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 29989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 29959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 29989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 30013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 30137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 30203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 30197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 30319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 30307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 30341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30497, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ n : ℕ, 30501 ≤ n → n ≤ 31000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 30497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, 30391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30553, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 30539, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 30577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 30559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, 30557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30689, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30661, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, 30649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 30713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30881, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 30859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 30871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 30983, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ n : ℕ, 31001 ≤ n → n ≤ 31500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨19, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 30983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 30949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 30937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 31019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 31319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 31333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 31391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 31393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 31397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, 31327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31489, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ n : ℕ, 31501 ≤ n → n ≤ 32000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨13, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31481, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 31543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 31667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31741, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 31729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31817, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, 31771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31859, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 31873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 31907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 31891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 31883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 31973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 31991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 31991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 31991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 31981, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ n : ℕ, 32001 ≤ n → n ≤ 32500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨11, 31991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 31991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 31981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32063, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32077, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 32089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 32237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32497, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ n : ℕ, 32501 ≤ n → n ≤ 33000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 32497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 32497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 32633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, 32563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 32647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 32717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32789, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 32831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 32843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 32801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 32941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 32887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 32993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32993, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ n : ℕ, 33001 ≤ n → n ≤ 33500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 32983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 32999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 32971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33071, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33091, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, 33073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 33191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 33179, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 33211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 33191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 33223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 33203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 33247, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33289, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33347, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33349, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33391, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 33377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 33413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33493, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ n : ℕ, 33501 ≤ n → n ≤ 34000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨23, 33479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33577, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 33637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 33641, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 33647, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33773, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 33769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 33889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 33997, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ n : ℕ, 34001 ≤ n → n ≤ 34500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 33941, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 33911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 33997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34033, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, 33923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 34039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 34057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, 34061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 34273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34403, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 34369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 34381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34429, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34471, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34487, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ n : ℕ, 34501 ≤ n → n ≤ 35000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3, 34499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34513, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34519, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 34487, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 34511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34673, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34757, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 34747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34763, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34807, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 34781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34843, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34849, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 34819, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34939, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34949, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 34981, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ n : ℕ, 35001 ≤ n → n ≤ 35500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨41, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 34963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 34961, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 34981, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35027, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35059, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35081, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 35107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 35089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 35149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 35153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 35201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 35159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35257, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 35227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35311, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 35317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35381, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 35323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35407, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 35423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 35447, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ n : ℕ, 35501 ≤ n → n ≤ 36000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨11, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 35447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35491, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35531, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35533, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 35521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 35569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 35593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, 35603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, 35591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 35617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, 35597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 35677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35771, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35759, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 35731, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35797, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 35801, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 35837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 35879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 35933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 35923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 35951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 35911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 35969, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 35983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 35993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35993, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ n : ℕ, 36001 ≤ n → n ≤ 36500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3, 35999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 35999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 35999, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 35977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36017, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 35983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 36011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36073, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36067, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 36109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36269, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 36307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 36343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 36319, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 36373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 36389, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36433, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 36383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36473, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36479, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36497, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ n : ℕ, 36501 ≤ n → n ≤ 37000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 36457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36523, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36527, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36559, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36599, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, 36583, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36683, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36697, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36721, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 36677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36739, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36809, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 36781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 36787, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 36793, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36913, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36919, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 36931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 36943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 36947, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 36979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 36997, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ n : ℕ, 37001 ≤ n → n ≤ 37500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 36997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 36997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 36929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37003, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37021, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 37049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 37039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37087, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 37061, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37223, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 37201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37277, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37307, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37361, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37379, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 37357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 37363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37423, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 37409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37441, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37493, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37493, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ n : ℕ, 37501 ≤ n → n ≤ 38000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨13, 37489, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37517, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37507, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37529, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37549, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37573, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37571, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37589, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37579, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37633, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 37591, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37657, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37663, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37717, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 37649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, 37619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 37691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 37699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 37747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37811, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 37799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37853, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37897, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 37889, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 37879, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37951, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37963, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 37957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37987, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 37993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 37997, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ n : ℕ, 38001 ≤ n → n ≤ 38500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 37993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37991, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 37993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38011, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38083, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, 37997, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 38069, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, 38039, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38197, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38281, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38287, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 38333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38351, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 38329, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 38327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 38393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38459, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ n : ℕ, 38501 ≤ n → n ≤ 39000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨41, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 38459, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, 38453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, 38449, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38543, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 38461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38557, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38561, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38593, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38609, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38629, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38653, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38669, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38693, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38699, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38711, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38713, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38723, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38707, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38737, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 38729, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38803, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 38783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38833, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, 38747, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38861, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38867, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38873, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38891, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 38851, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38921, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38921, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38917, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38923, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 38921, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38959, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, 38933, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 38993, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ n : ℕ, 39001 ≤ n → n ≤ 39500 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨31, 38971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 38993, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 38977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39023, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 38971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39043, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 39047, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39079, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39097, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 39113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39191, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39199, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39227, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 39239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 39229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39251, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 39241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39323, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39341, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39359, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 39301, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39373, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39383, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 39371, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39397, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39419, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39409, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39439, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39451, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 39443, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39461, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 39439, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ n : ℕ, 39501 ≤ n → n ≤ 40000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3, 39499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39509, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39521, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39551, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39563, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, 39511, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, 39499, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, 39541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39619, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, 39569, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39631, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39679, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39667, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39703, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, 39671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39709, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39727, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39749, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39769, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39791, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39799, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39827, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39829, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39841, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39863, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, 39869, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39883, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, 39887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, 39929, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, 39901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39971, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, 39937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39983, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, 39989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, 39989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, 39989, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, 39979, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, 39989, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a007944_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c30001 : n ≤ 30500
  · exact C30001 n (by omega) c30001 x0
  by_cases c30501 : n ≤ 31000
  · exact C30501 n (by omega) c30501 x0
  by_cases c31001 : n ≤ 31500
  · exact C31001 n (by omega) c31001 x0
  by_cases c31501 : n ≤ 32000
  · exact C31501 n (by omega) c31501 x0
  by_cases c32001 : n ≤ 32500
  · exact C32001 n (by omega) c32001 x0
  by_cases c32501 : n ≤ 33000
  · exact C32501 n (by omega) c32501 x0
  by_cases c33001 : n ≤ 33500
  · exact C33001 n (by omega) c33001 x0
  by_cases c33501 : n ≤ 34000
  · exact C33501 n (by omega) c33501 x0
  by_cases c34001 : n ≤ 34500
  · exact C34001 n (by omega) c34001 x0
  by_cases c34501 : n ≤ 35000
  · exact C34501 n (by omega) c34501 x0
  by_cases c35001 : n ≤ 35500
  · exact C35001 n (by omega) c35001 x0
  by_cases c35501 : n ≤ 36000
  · exact C35501 n (by omega) c35501 x0
  by_cases c36001 : n ≤ 36500
  · exact C36001 n (by omega) c36001 x0
  by_cases c36501 : n ≤ 37000
  · exact C36501 n (by omega) c36501 x0
  by_cases c37001 : n ≤ 37500
  · exact C37001 n (by omega) c37001 x0
  by_cases c37501 : n ≤ 38000
  · exact C37501 n (by omega) c37501 x0
  by_cases c38001 : n ≤ 38500
  · exact C38001 n (by omega) c38001 x0
  by_cases c38501 : n ≤ 39000
  · exact C38501 n (by omega) c38501 x0
  by_cases c39001 : n ≤ 39500
  · exact C39001 n (by omega) c39001 x0
  exact C39501 n (by omega) h2 x0
